"""Chụp ảnh hàng loạt link, tìm link trỏ về website và đánh dấu lên ảnh."""
import csv, hmac, io, ipaddress, os, queue, re, shutil, socket, threading, time, uuid, zipfile
from pathlib import Path
from urllib.parse import quote, urlsplit

import boto3
import requests
from botocore.config import Config
from flask import Flask, Response, abort, jsonify, request, send_file
from playwright.sync_api import sync_playwright

PASSWORD = os.environ.get("APP_PASSWORD", "")
MAX_LINKS = int(os.environ.get("MAX_LINKS", "200"))
WAIT_SECONDS = int(os.environ.get("WAIT_SECONDS", "20"))   # bỏ cuộc sau chừng này giây không có gì mới
MORE_SECONDS = int(os.environ.get("MORE_SECONDS", "45"))   # tổng thời gian tối đa để bấm "Xem thêm bình luận"
WORKERS = max(1, min(8, int(os.environ.get("WORKERS", "3"))))  # số link chụp cùng lúc, mỗi luồng là một trình duyệt
PER_HOST = 2                                               # tối đa 2 link cùng lúc trên một trang web
KEEP_HOURS = float(os.environ.get("KEEP_HOURS", "24"))      # tự xóa ảnh sau khi chụp xong chừng này giờ
ALLOW_PRIVATE = os.environ.get("ALLOW_PRIVATE") == "1"     # chỉ dùng khi chạy thử trên máy
OUT = Path(os.environ.get("OUT_DIR", "/tmp/shots"))

def env(name):
    return os.environ.get(name, "").strip()


# Cloudflare R2
R2_ENDPOINT = env("R2_ENDPOINT") or f"https://{env('R2_ACCOUNT_ID')}.r2.cloudflarestorage.com"
R2_BUCKET = env("R2_BUCKET")
R2_PUBLIC_URL = env("R2_PUBLIC_URL").rstrip("/")
if R2_PUBLIC_URL and not R2_PUBLIC_URL.startswith("http"):
    R2_PUBLIC_URL = "https://" + R2_PUBLIC_URL
R2_NEEDS = ["R2_ACCOUNT_ID", "R2_ACCESS_KEY_ID", "R2_SECRET_ACCESS_KEY", "R2_BUCKET", "R2_PUBLIC_URL"]
# ImgBB
IMGBB_KEY = env("IMGBB_API_KEY")
IMGBB_URL = "https://api.imgbb.com/1/upload"

# Các biến còn thiếu của từng nơi lưu; rỗng nghĩa là dùng được.
MISSING = {"r2": [n for n in R2_NEEDS if not env(n)], "imgbb": [] if IMGBB_KEY else ["IMGBB_API_KEY"]}

app = Flask(__name__)
lock = threading.Lock()
job = {"id": None, "running": False, "stop": False, "total": 0, "rows": []}

FIND_JS = """(domain) => {
  const d = domain.replace(/[.*+?^${}()|[\\]\\\\]/g, '\\\\$&');
  const re = new RegExp('(^|[^a-z0-9-])' + d + '($|[^a-z0-9.-])', 'i');
  for (const a of document.querySelectorAll('a[href]')) {
    let h = a.href; try { h = decodeURIComponent(h); } catch (e) {}
    const b = a.getBoundingClientRect();
    if (re.test(h) && b.width > 0 && b.height > 0 && getComputedStyle(a).visibility !== 'hidden') return a;
  }
  return null;
}"""

# Bấm nút "Xem thêm bình luận" cuối cùng đang hiện (nhiều ngôn ngữ).
MORE_JS = """() => {
  const more = /(^|\\s)(more|más|mais|plus|mehr|thêm|altri|lebih|meer)(\\s|$)/i;
  const cmt = /comment|comentario|comentário|kommentar|bình luận|commenti|komentar|reacties/i;
  const list = [...document.querySelectorAll('button, [role=button]')].filter(b => {
    const t = (b.innerText || '').normalize('NFC').trim();
    return t.length < 50 && more.test(t) && cmt.test(t) && !b.disabled && !b.closest('a[href]') && b.getClientRects().length;
  });
  const b = list.pop();
  if (!b) return false;
  b.click();
  return true;
}"""

# Vẽ ghi chú (và mũi tên nếu tìm thấy link) đè lên trang trước khi chụp.
MARK_JS = """({box, lines}) => {
  const W = innerWidth, H = innerHeight, NS = 'http://www.w3.org/2000/svg';
  const note = document.createElement('div');
  note.style.cssText = 'all:initial;position:fixed;left:12px;bottom:12px;z-index:2147483647;background:#fff;border:2px solid red;padding:8px 12px;font:15px/1.5 Arial,sans-serif;color:#000;max-width:70vw;overflow-wrap:anywhere;white-space:pre-wrap';
  note.textContent = lines.join('\\n');
  document.documentElement.appendChild(note);
  if (!box) return;
  const n = note.getBoundingClientRect();
  const svg = document.createElementNS(NS, 'svg');
  svg.setAttribute('width', W); svg.setAttribute('height', H);
  svg.style.cssText = 'position:fixed;left:0;top:0;z-index:2147483647;pointer-events:none';
  const add = (tag, attrs) => { const e = document.createElementNS(NS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]); svg.appendChild(e); };
  add('rect', {x: box.x-4, y: box.y-3, width: box.width+8, height: box.height+6, fill: 'none', stroke: 'red', 'stroke-width': 2});
  const x1 = box.x + box.width/2, y1 = box.y + box.height + 4, x2 = n.left + Math.min(170, n.width/2), y2 = n.top - 4;
  const g = Math.atan2(y2-y1, x2-x1), p = s => (x2-16*Math.cos(g+s)) + ',' + (y2-16*Math.sin(g+s));
  add('line', {x1, y1, x2, y2, stroke: 'red', 'stroke-width': 3});
  add('polygon', {points: x2+','+y2+' '+p(.4)+' '+p(-.4), fill: 'red'});
  document.documentElement.appendChild(svg);
}"""


def clean_domain(value):
    value = re.sub(r"^https?://", "", value.strip().lower())
    return re.sub(r"^www\.", "", re.split(r"[/?#:]", value)[0]).strip(".")


def parse_list(text, default_domain):
    """Mỗi dòng: link, hoặc link <Tab> website (chép 2 cột từ Google Sheets)."""
    items = []
    for line in text.splitlines():
        cols = [c.strip() for c in line.split("\t") if c.strip()]
        if not cols or not re.match(r"https?://\S+$", cols[0], re.I):
            continue
        items.append((cols[0], clean_domain(cols[1]) if len(cols) > 1 else default_domain))
    return items


def public_host(host, cache):
    """Không cho mở địa chỉ nội bộ của máy chủ."""
    if ALLOW_PRIVATE:
        return True
    if host not in cache:
        try:
            ips = {i[4][0].split("%")[0] for i in socket.getaddrinfo(host, None)}
            cache[host] = bool(ips) and all(ipaddress.ip_address(i).is_global for i in ips)
        except (OSError, ValueError):
            cache[host] = False
    return cache[host]


def find_link(page, domain):
    for frame in page.frames:
        try:
            el = frame.evaluate_handle(FIND_JS, domain).as_element()
            if el:
                return el
        except Exception:
            continue  # khung đang tải lại
    return None


def click_more(page):
    for frame in page.frames:
        try:
            if frame.evaluate(MORE_JS):
                return True
        except Exception:
            continue
    return False


def search(page, domain, quiet, limit, expand):
    """Chờ `quiet` giây không cuộn (để trang tự nhảy tới comment), rồi cuộn và mở thêm bình luận."""
    start = last_new = time.time()
    while True:
        el = find_link(page, domain)
        now = time.time()
        if el:
            return el
        if now - start < quiet:
            page.wait_for_timeout(500)
            last_new = time.time()
            continue
        if now - last_new > WAIT_SECONDS or now - start > limit:
            return None
        page.mouse.wheel(0, 900)  # cuộn để trang tải phần comment
        page.wait_for_timeout(700)
        if expand and click_more(page):
            last_new = time.time()
            page.wait_for_timeout(1300)


def shoot(browser, url, domain, path, cache):
    if not public_host(urlsplit(url).hostname or "", cache):
        raise ValueError("Không mở được địa chỉ này")
    ctx = browser.new_context(viewport={"width": 1600, "height": 900}, locale="vi-VN",
                              timezone_id="Asia/Ho_Chi_Minh")
    try:
        def guard(route):
            u = urlsplit(route.request.url)
            if route.request.resource_type == "media":
                route.abort()  # không tải video, âm thanh
            elif u.scheme in ("http", "https") and not public_host(u.hostname or "", cache):
                route.abort()
            else:
                route.continue_()
        ctx.route("**/*", guard)
        page = ctx.new_page()
        res = page.goto(url, wait_until="domcontentloaded", timeout=45000)
        code = res.status if res else 0
        el = None
        if domain:
            page.mouse.move(800, 450)
            # Link dẫn thẳng tới một comment (Wix dùng ?commentId=...)
            deep = re.search(r"[?&#]comment[-_]?id=|#comment", url, re.I)
            if deep:
                el = search(page, domain, quiet=8, limit=18, expand=False)
                if not el:
                    page.reload(wait_until="domcontentloaded", timeout=45000)
            if not el:
                el = search(page, domain, quiet=8 if deep else 1.5, limit=MORE_SECONDS, expand=True)
        else:
            page.wait_for_timeout(5000)

        box, href, text = None, "", ""
        if el:
            href = el.evaluate("e => e.href")
            text = (el.inner_text() or "").strip()[:80]
            el.evaluate("e => e.scrollIntoView({block:'center', behavior:'instant'})")
            page.wait_for_timeout(1200)
            box = el.bounding_box()
        lines = ["Trang: " + url]
        if el:
            lines.append(f"Link {text or '(ảnh)'}: {href}")
        elif domain:
            lines.append("Không thấy link trỏ về " + domain)
        page.evaluate(MARK_JS, {"box": box, "lines": lines})
        page.screenshot(path=str(path), timeout=30000)
        if code >= 400:
            status = f"Trang báo lỗi HTTP {code}"
        elif not domain:
            status = "Đã chụp"
        else:
            status = "Có link" if el else "Không thấy link"
        return status, text, href
    finally:
        ctx.close()


def upload_r2(path, job_id):
    client = boto3.session.Session().client(
        "s3", endpoint_url=R2_ENDPOINT, region_name="auto",
        aws_access_key_id=env("R2_ACCESS_KEY_ID"), aws_secret_access_key=env("R2_SECRET_ACCESS_KEY"),
        config=Config(signature_version="s3v4", s3={"addressing_style": "path"}, connect_timeout=15, read_timeout=60,
                      request_checksum_calculation="when_required", response_checksum_validation="when_required"))
    key = f"{time.strftime('%Y-%m-%d')}/{job_id[:16]}/{path.name}"
    client.put_object(Bucket=R2_BUCKET, Key=key, Body=path.read_bytes(), ContentType="image/png")
    return f"{R2_PUBLIC_URL}/{quote(key)}"


def upload_imgbb(path, job_id):
    with path.open("rb") as f:
        res = requests.post(IMGBB_URL, data={"key": IMGBB_KEY, "name": path.stem},
                            files={"image": (path.name, f, "image/png")}, timeout=90)
    try:
        body = res.json()
    except ValueError:
        body = {}
    if not res.ok or not body.get("success"):
        raise RuntimeError((body.get("error") or {}).get("message") or f"HTTP {res.status_code}")
    return body["data"]["url"]


UPLOADERS = {"r2": upload_r2, "imgbb": upload_imgbb}


def upload(store, path, job_id):
    """Trả về (link, lỗi). Thử lại một lần nếu hỏng."""
    for attempt in range(2):
        try:
            return UPLOADERS[store](path, job_id), ""
        except Exception as e:
            error = str(e).splitlines()[0][:150] if str(e) else type(e).__name__
            time.sleep(0 if attempt else 2)
    return "", error


def work(job_id, todo, stores, folder, cache, slots):
    """Một luồng: có trình duyệt riêng, lấy dần link trong danh sách chung."""
    try:
        with sync_playwright() as p:
            browser = None
            while not job["stop"]:
                try:
                    i, url, domain = todo.get_nowait()
                except queue.Empty:
                    break
                host = (urlsplit(url).hostname or "").lower()
                name = f"{i:03d}-{re.sub(r'[^a-z0-9.-]', '', host)}.png"
                row = {"n": i, "url": url, "domain": domain, "status": "", "text": "", "href": "", "img": "",
                       "r2": "", "imgbb": "", "upload_error": ""}
                try:
                    with slots[host]:
                        if browser is None or not browser.is_connected():
                            browser = p.chromium.launch(args=["--disable-dev-shm-usage"])
                        row["status"], row["text"], row["href"] = shoot(browser, url, domain, folder / name, cache)
                    row["img"] = name
                except Exception as e:
                    msg = (str(e).splitlines() or [type(e).__name__])[0][:150]
                    row["status"] = "Lỗi: " + ("trang tải quá lâu" if "Timeout" in msg else msg)
                if row["img"]:
                    errors = []
                    for store in stores:
                        row[store], error = upload(store, folder / name, job_id)
                        if error:
                            errors.append(f"{store.upper()}: {error}")
                    row["upload_error"] = "; ".join(errors)
                job["rows"].append(row)
            if browser:
                browser.close()
    except Exception as e:
        job["error"] = (str(e).splitlines() or [type(e).__name__])[0][:200]


def expire(job_id):
    """Xóa ảnh đã quá hạn; bảng kết quả và link ảnh vẫn giữ."""
    with lock:
        if job["id"] != job_id or job["running"]:
            return  # đã có lượt mới, ảnh cũ đã được xóa khi lượt đó bắt đầu
        for r in job["rows"]:
            r["img"] = ""
        job["expired"] = True
        shutil.rmtree(OUT / job_id, ignore_errors=True)


def run(job_id, items, stores):
    try:
        shutil.rmtree(OUT, ignore_errors=True)  # xóa ảnh của các lượt trước
        folder = OUT / job_id
        folder.mkdir(parents=True, exist_ok=True)
        todo, slots = queue.Queue(), {}
        for i, (url, domain) in enumerate(items, 1):
            todo.put((i, url, domain))
            slots.setdefault((urlsplit(url).hostname or "").lower(), threading.Semaphore(PER_HOST))
        threads = [threading.Thread(target=work, args=(job_id, todo, stores, folder, {}, slots), daemon=True)
                   for _ in range(min(WORKERS, len(items)))]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        job["rows"] = sorted(job["rows"], key=lambda r: r["n"])  # trả về đúng thứ tự đã dán
    except Exception as e:
        job["error"] = str(e)[:200]
    finally:
        job["running"] = False
        timer = threading.Timer(KEEP_HOURS * 3600, expire, [job_id])
        timer.daemon = True
        timer.start()


@app.before_request
def auth():
    if request.path == "/health":
        return None
    if not PASSWORD:
        return Response("Chưa đặt biến APP_PASSWORD trên Railway.", 503)
    a = request.authorization
    if not a or not hmac.compare_digest((a.password or "").encode(), PASSWORD.encode()):
        return Response("Cần mật khẩu", 401, {"WWW-Authenticate": 'Basic realm="Chup link"'})


@app.get("/health")
def health():
    return "ok"


@app.get("/")
def index():
    return PAGE


@app.post("/start")
def start():
    data = request.get_json()  # bắt buộc JSON
    items = parse_list(str(data.get("links", "")), clean_domain(str(data.get("domain", ""))))
    if not items:
        return jsonify(error="Chưa có link hợp lệ (phải bắt đầu bằng http:// hoặc https://)."), 400
    stores = [s for s in UPLOADERS if s in (data.get("stores") or [])]
    for s in stores:
        if MISSING[s]:
            return jsonify(error=f"Chưa đủ biến cho {s.upper()}: " + ", ".join(MISSING[s])), 400
    if len(items) > MAX_LINKS:
        return jsonify(error=f"Có {len(items)} link, mỗi lần chạy tối đa {MAX_LINKS}."), 400
    with lock:
        if job["running"]:
            return jsonify(error="Đang có một lượt chạy, hãy chờ xong hoặc bấm Dừng."), 409
        job.clear()
        job.update(id=uuid.uuid4().hex, running=True, stop=False, total=len(items), rows=[])
    threading.Thread(target=run, args=(job["id"], items, stores), daemon=True).start()
    return jsonify(ok=True)


@app.post("/stop")
def stop():
    request.get_json()
    job["stop"] = True
    return jsonify(ok=True)


@app.get("/stores")
def stores_info():
    return jsonify(MISSING)


@app.get("/status")
def status():
    return jsonify(job)


@app.get("/img/<job_id>/<name>")
def img(job_id, name):
    if job_id != job["id"] or name not in {r["img"] for r in job["rows"] if r["img"]}:
        abort(404)
    return send_file(OUT / job_id / name)


@app.get("/zip")
def download():
    if not job["id"]:
        abort(404)
    rows = sorted(job["rows"], key=lambda r: r["n"])
    table = io.StringIO()
    w = csv.writer(table)
    w.writerow(["STT", "URL", "Website", "Trạng thái", "Anchor", "Link tìm thấy", "Ảnh", "Link ảnh R2", "Link ảnh ImgBB", "Lỗi tải ảnh lên"])
    for r in rows:
        # Thêm dấu ' để Excel không hiểu nội dung lấy từ trang web là công thức
        w.writerow([("'" + v) if isinstance(v, str) and v[:1] in "=+-@" and v else v
                    for v in (r["n"], r["url"], r["domain"], r["status"], r["text"], r["href"], r["img"],
                              r["r2"], r["imgbb"], r["upload_error"])])
    path = OUT / job["id"] / "ket-qua.zip"
    path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(path, "w") as z:
        z.writestr("ket-qua.csv", "\ufeff" + table.getvalue())
        for r in rows:
            if r["img"]:
                z.write(OUT / job["id"] / r["img"], r["img"])
    return send_file(path, as_attachment=True, download_name="ket-qua.zip")


PAGE = """<!DOCTYPE html><html lang="vi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Chụp link hàng loạt</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f4f7fb;color:#172033;font:15px/1.5 Arial,sans-serif}
main{max-width:1100px;margin:24px auto;padding:24px;background:#fff;border-radius:12px}
h1{margin:0 0 16px;font-size:24px}label{display:block;font-weight:700;margin:14px 0 6px}
textarea,input{width:100%;padding:11px;border:1px solid #98a2b3;border-radius:8px;font:inherit}textarea{height:200px}
small{color:#667085}fieldset{margin:16px 0 0;border:1px solid #98a2b3;border-radius:8px}legend{font-weight:700}
.ck{font-weight:400;margin:6px 0}.ck input{width:auto;margin-right:6px}.bar{display:flex;gap:10px;margin:16px 0;flex-wrap:wrap}
button,.btn{border:0;border-radius:8px;padding:11px 18px;font:700 15px Arial;cursor:pointer;background:#e4e9f1;color:#172033;text-decoration:none}
#go{background:#2563eb;color:#fff}button:disabled{opacity:.5;cursor:default}
.scroll{overflow-x:auto}table{width:100%;border-collapse:collapse}th,td{padding:8px;border-bottom:1px solid #e4e9f1;text-align:left;vertical-align:top;overflow-wrap:anywhere}
td img{width:200px;border:1px solid #ccc;display:block}.ok{color:#067647;font-weight:700}.bad{color:#b42318;font-weight:700}
</style></head><body><main><h1>Chụp link hàng loạt</h1>
<label for="domain">Website cần tìm trên trang</label><input id="domain" placeholder="vidu.com">
<label for="links">Danh sách link</label><textarea id="links" placeholder="https://..."></textarea>
<small>Mỗi dòng một link. Nếu mỗi link có website riêng, chép 2 cột (link, website) từ Google Sheets rồi dán vào đây.</small>
<fieldset><legend>Tải ảnh lên</legend>
<label class="ck"><input type="checkbox" value="r2"> Cloudflare R2 <small></small></label>
<label class="ck"><input type="checkbox" value="imgbb"> ImgBB <small></small></label></fieldset>
<div class="bar"><button id="go">Bắt đầu chụp</button><button id="stop" disabled>Dừng</button>
<a class="btn" id="zip" href="/zip" hidden>Tải ảnh và bảng kết quả (.zip)</a>
<button id="copy" hidden>Chép bảng để dán vào Google Sheets</button></div>
<p id="msg" role="status"></p>
<div class="scroll"><table id="t" hidden><thead><tr><th>#</th><th>Link</th><th>Trạng thái</th><th>Link tìm thấy</th><th>Ảnh</th><th>Link ảnh</th></tr></thead><tbody></tbody></table></div>
</main><script>
const $=id=>document.getElementById(id),body=document.querySelector('tbody');let shown=0,jobId=null,timer,last=[];
const post=(u,d={})=>fetch(u,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(d)});
function cell(tr,t,c){const d=tr.insertCell();d.textContent=t;if(c)d.className=c;return d}
async function poll(){clearTimeout(timer);let s;
 try{s=await(await fetch('/status')).json()}catch(e){timer=setTimeout(poll,3000);return}
 if(s.id!==jobId||!s.running){jobId=s.id;shown=0;body.innerHTML=''}
 for(;shown<s.rows.length;shown++){const r=s.rows[shown],tr=body.insertRow();
  cell(tr,r.n);cell(tr,r.url);cell(tr,r.status,['Có link','Đã chụp'].includes(r.status)?'ok':'bad');cell(tr,r.href?r.text+' → '+r.href:'');
  const d=cell(tr,'');if(r.img){const a=document.createElement('a'),i=new Image();a.href=i.src='/img/'+s.id+'/'+r.img;a.target='_blank';i.alt='Ảnh chụp '+r.n;i.loading='lazy';a.append(i);d.append(a)}
  const u=cell(tr,'');for(const [k,n] of [['r2','R2'],['imgbb','ImgBB']])if(r[k]){const p=document.createElement('div'),a=document.createElement('a');a.href=a.textContent=r[k];a.target='_blank';a.rel='noopener noreferrer';p.append(n+': ',a);u.append(p)}
  if(r.upload_error){const e=document.createElement('div');e.className='bad';e.textContent='Không tải lên được. '+r.upload_error;u.append(e)}}
 last=s.rows;$('copy').hidden=!s.rows.length||s.running;
 $('t').hidden=!s.rows.length;$('zip').hidden=!s.rows.length||s.running;$('go').disabled=s.running;$('stop').disabled=!s.running;
 if(s.id){const n=s.rows.filter(r=>r.status==='Có link').length;
  $('msg').textContent=(s.error?'Lỗi: '+s.error+' · ':'')+(s.running?'Đang chụp: ':'Đã xong: ')+s.rows.length+'/'+s.total+' · Có link: '+n+(s.expired?' · Ảnh trên máy chủ đã tự xóa vì quá hạn':'')}
 if(s.running)timer=setTimeout(poll,2000)}
$('go').onclick=async()=>{$('go').disabled=true;const r=await post('/start',{links:$('links').value,domain:$('domain').value,stores:[...document.querySelectorAll('.ck input:checked')].map(x=>x.value)});
 if(!r.ok){$('msg').textContent=(await r.json()).error;$('go').disabled=false;return}poll()};
fetch('/stores').then(r=>r.json()).then(m=>document.querySelectorAll('.ck').forEach(l=>{const i=l.querySelector('input'),x=m[i.value];i.disabled=!!x.length;i.checked=!x.length;if(x.length)l.querySelector('small').textContent='(chưa dùng được, thiếu biến: '+x.join(', ')+')'}));
$('copy').onclick=async()=>{const c=v=>{v=String(v).replace(/\\s+/g,' ');return /^[=+@-]/.test(v)?"'"+v:v};
 const t=[['URL','Trạng thái','Link tìm thấy','Link ảnh R2','Link ảnh ImgBB'],...last.map(r=>[r.url,r.status,r.href,r.r2,r.imgbb])].map(r=>r.map(c).join('\\t')).join('\\n');
 try{await navigator.clipboard.writeText(t);$('copy').textContent='Đã chép'}catch(e){$('copy').textContent='Không chép được, hãy tải file .zip'}
 setTimeout(()=>$('copy').textContent='Chép bảng để dán vào Google Sheets',2500)};
$('stop').onclick=()=>{post('/stop');$('msg').textContent='Đang dừng sau các link đang chụp...'};poll();
</script></body></html>"""

if __name__ == "__main__":
    app.run(port=8000, threaded=True)
