'use strict';
{
const $ = id => document.getElementById(id);
const cv = $('cv'), ctx = cv.getContext('2d'), ov = $('ov'), octx = ov.getContext('2d');
const off = document.createElement('canvas'), offx = off.getContext('2d');
const ovOff = document.createElement('canvas'), ovOffx = ovOff.getContext('2d');

// ---------------- FFT ----------------
function makeFFT(n) {
  const lev = Math.log2(n), rev = new Uint32Array(n), cos = new Float32Array(n / 2), sin = new Float32Array(n / 2), win = new Float32Array(n);
  for (let i = 0; i < n; i++) { let r = 0; for (let b = 0; b < lev; b++) r |= ((i >> b) & 1) << (lev - 1 - b); rev[i] = r; }
  for (let i = 0; i < n / 2; i++) { cos[i] = Math.cos(2 * Math.PI * i / n); sin[i] = Math.sin(2 * Math.PI * i / n); }
  let wsum = 0; for (let i = 0; i < n; i++) { win[i] = 0.5 - 0.5 * Math.cos(2 * Math.PI * i / (n - 1)); wsum += win[i]; }
  const re = new Float32Array(n), im = new Float32Array(n), norm = 2 / wsum;
  // src: Float32Array, at: start index, out: Uint8Array slice target (bins = n/2)
  return function (src, at, out, o) {
    for (let i = 0; i < n; i++) { const j = rev[i]; re[j] = src[at + i] * win[i]; im[j] = 0; }
    for (let size = 2; size <= n; size <<= 1) {
      const half = size >> 1, step = n / size;
      for (let s = 0; s < n; s += size) for (let k = 0; k < half; k++) {
        const a = s + k, b = a + half, c = cos[k * step], d = -sin[k * step];
        const tr = re[b] * c - im[b] * d, ti = re[b] * d + im[b] * c;
        re[b] = re[a] - tr; im[b] = im[a] - ti; re[a] += tr; im[a] += ti;
      }
    }
    for (let k = 0; k < n / 2; k++) {
      const m = Math.sqrt(re[k] * re[k] + im[k] * im[k]) * norm;
      const db = 20 * Math.log10(m + 1e-12);
      out[o + k] = db <= -140 ? 0 : db >= 0 ? 255 : Math.round((db + 140) * 255 / 140);
    }
  };
}
const q2db = q => q * 140 / 255 - 140;

// ---------------- data ----------------
// S: samples + quantised spectrogram (frames x bins, 0..255 ⇔ -140..0 dB)
let S = null;
function newStore(sr, capSamples, N) {
  const hop = N / 4, bins = N / 2, capFrames = Math.max(1, Math.floor(Math.max(0, capSamples - N) / hop) + 1);
  return { at: new Date(), name: '', sr, N, hop, bins, samples: new Float32Array(capSamples), len: 0, spec: new Uint8Array(capFrames * bins), frames: 0, capFrames, fft: makeFFT(N) };
}
function computeFrames(limit = Infinity) {
  let n = 0;
  while (n < limit && S.frames < S.capFrames && S.frames * S.hop + S.N <= S.len) {
    S.fft(S.samples, S.frames * S.hop, S.spec, S.frames * S.bins); S.frames++; n++;
  }
  return S.frames * S.hop + S.N <= S.len && S.frames < S.capFrames;
}
const dur = () => S ? S.len / S.sr : +$('dur').value;
const nyq = () => S ? S.sr / 2 : 24000;
const binHz = () => S.sr / S.N;
const frameT = k => (k * S.hop + S.N / 2) / S.sr;

// ---------------- view ----------------
let V = { t0: 0, t1: 10, f0: 0, f1: 10000 }, logF = false, hist = [], mode = 'pan';
// state: idle / proc / live (mic on, not saving) / rec (mic on, saving)
const isLive = () => state === 'live' || state === 'rec';
let sel = null, state = 'idle', tapT = null, tapF = null, playT = null, liveWin = 10;
const LOGMIN = 20;
const fd = f => logF ? Math.log10(Math.max(f, LOGMIN)) : f;   // Hz → display space
const df = d => logF ? 10 ** d : d;                            // display space → Hz
function clampV() {
  const D = dur(), minT = S ? Math.max(4 * S.hop / S.sr, 0.02) : 0.05;
  let w = Math.min(D, Math.max(minT, V.t1 - V.t0));
  if (!isLive()) { if (V.t0 < 0) V.t0 = 0; if (V.t0 + w > D) V.t0 = Math.max(0, D - w); V.t1 = V.t0 + w; }
  const lo = fd(logF ? LOGMIN : 0), hi = fd(nyq());
  let a = fd(Math.max(V.f0, logF ? LOGMIN : 0)), b = fd(V.f1);
  const minF = logF ? 0.05 : 20, span = Math.min(hi - lo, Math.max(minF, b - a));
  if (a < lo) a = lo; if (a + span > hi) a = hi - span; b = a + span;
  V.f0 = df(a); V.f1 = df(b); if (!logF && V.f0 < 0.5) V.f0 = 0;
}
function push() { hist.push({ ...V }); if (hist.length > 60) hist.shift(); }
function fullTime() { V.t0 = 0; V.t1 = Math.max(dur(), 0.05); }

// ---------------- colour ----------------
const STOPS = [[0, 0, 4], [40, 11, 84], [101, 21, 110], [159, 42, 99], [212, 72, 66], [245, 125, 21], [250, 193, 39], [252, 255, 164]];
const BG = 0xff0a0605; // #05060a as ABGR
let lut = new Uint32Array(256);
function buildLut() {
  const top = +$('top').value, range = +$('range').value;
  for (let q = 0; q < 256; q++) {
    let t = (q2db(q) - (top - range)) / range; t = t < 0 ? 0 : t > 1 ? 1 : t;
    const p = t * (STOPS.length - 1), i = Math.min(STOPS.length - 2, Math.floor(p)), f = p - i, A = STOPS[i], B = STOPS[i + 1];
    const r = A[0] + (B[0] - A[0]) * f, g = A[1] + (B[1] - A[1]) * f, b = A[2] + (B[2] - A[2]) * f;
    lut[q] = (255 << 24) | (Math.round(b) << 16) | (Math.round(g) << 8) | Math.round(r);
  }
  $('topO').textContent = top + ' dB'; $('rangeO').textContent = range + ' dB';
  dirtyOv = true;
}

// render spectrogram region into an offscreen canvas of W x H pixels
function renderTo(cnv, cx, W, H, t0, t1, f0, f1) {
  if (cnv.width !== W || cnv.height !== H) { cnv.width = W; cnv.height = H; }
  const img = cx.createImageData(W, H), px = new Uint32Array(img.data.buffer);
  if (!S || !S.frames) { px.fill(BG); cx.putImageData(img, 0, 0); return; }
  const bins = S.bins, bh = binHz(), d0 = fd(f0), d1 = fd(f1);
  const rb0 = new Int32Array(H), rb1 = new Int32Array(H);
  for (let y = 0; y < H; y++) {
    const fa = df(d0 + (d1 - d0) * (1 - (y + 1) / H)) / bh, fb = df(d0 + (d1 - d0) * (1 - y / H)) / bh;
    let a = Math.round(fa), b = Math.max(a, Math.round(fb) - 1);
    rb0[y] = Math.max(0, Math.min(bins - 1, a)); rb1[y] = Math.max(0, Math.min(bins - 1, b));
  }
  const sr = S.sr, hop = S.hop, half = S.N / 2, spec = S.spec, last = S.frames - 1;
  for (let x = 0; x < W; x++) {
    const ta = t0 + (t1 - t0) * x / W, tb = t0 + (t1 - t0) * (x + 1) / W;
    let ka = Math.round((ta * sr - half) / hop), kb = Math.round((tb * sr - half) / hop) - 1;
    if (kb < ka) kb = ka;
    if (kb < 0 || ka > last || ta > S.len / sr) { for (let y = 0; y < H; y++) px[y * W + x] = BG; continue; }
    ka = Math.max(0, ka); kb = Math.min(last, kb);
    const ks = Math.max(1, Math.ceil((kb - ka + 1) / 4));
    for (let y = 0; y < H; y++) {
      const b0 = rb0[y], b1 = rb1[y], bs = Math.max(1, Math.ceil((b1 - b0 + 1) / 6));
      let m = 0;
      for (let k = ka; k <= kb; k += ks) { const o = k * bins; for (let b = b0; b <= b1; b += bs) { const v = spec[o + b]; if (v > m) m = v; } }
      px[y * W + x] = lut[m];
    }
  }
  cx.putImageData(img, 0, 0);
}

// ---------------- axes ----------------
function niceStep(span, n) { const raw = span / n, p = 10 ** Math.floor(Math.log10(raw)), e = raw / p; return (e >= 7.5 ? 10 : e >= 3.5 ? 5 : e >= 1.5 ? 2 : 1) * p; }
const fHz = f => f >= 1000 ? (+(f / 1000).toFixed(f >= 10000 ? 1 : 2)) + 'k' : String(Math.round(f));
const fT = (t, st) => { const dec = st >= 1 ? 0 : st >= 0.1 ? 1 : st >= 0.01 ? 2 : 3; if (t >= 60 && st >= 1) return Math.floor(t / 60) + ':' + String(Math.round(t % 60)).padStart(2, '0'); return t.toFixed(dec) + 's'; };
function fTicks(n) {
  if (!logF) { const st = niceStep(V.f1 - V.f0, n), out = []; for (let f = Math.ceil(V.f0 / st) * st; f <= V.f1 + 1e-6; f += st) out.push(f); return out; }
  const out = [], a = fd(V.f0), b = fd(V.f1), ms = b - a < 1.3 ? [1, 1.5, 2, 3, 5, 7] : b - a < 2.5 ? [1, 2, 5] : [1];
  for (let d = Math.floor(a); d <= Math.ceil(b); d++) for (const m of ms) { const f = m * 10 ** d; const x = Math.log10(f); if (x >= a && x <= b) out.push(f); }
  return out;
}

// ---------------- drawing ----------------
let P = { l: 50, r: 8, t: 8, b: 26, w: 0, h: 0 }, box = null, gesturing = false, cache = null, dirtyOv = true, lastOv = 0;
const px = t => P.l + (t - V.t0) / (V.t1 - V.t0) * P.w;
const py = f => P.t + (1 - (fd(f) - fd(V.f0)) / (fd(V.f1) - fd(V.f0))) * P.h;
const tAt = x => V.t0 + (x - P.l) / P.w * (V.t1 - V.t0);
const fAt = y => df(fd(V.f0) + (1 - (y - P.t) / P.h) * (fd(V.f1) - fd(V.f0)));
function fit(c, g) { const dpr = window.devicePixelRatio || 1, w = c.clientWidth, h = c.clientHeight; if (c.width !== Math.round(w * dpr) || c.height !== Math.round(h * dpr)) { c.width = Math.round(w * dpr); c.height = Math.round(h * dpr); } g.setTransform(dpr, 0, 0, dpr, 0, 0); return [w, h, dpr]; }

function draw() {
  const [w, h, dpr] = fit(cv, ctx), narrow = w < 520;
  P.l = narrow ? 42 : 52; P.b = narrow ? 22 : 26; P.w = Math.max(10, w - P.l - P.r); P.h = Math.max(10, h - P.t - P.b);
  ctx.fillStyle = '#05060a'; ctx.fillRect(0, 0, w, h);
  // while a finger moves, stretch the last rendered picture (fast) and re-render coarsely at most every 90 ms
  const now = performance.now(), sc = isLive() ? 1 : gesturing ? 0.6 : Math.min(dpr, 2);
  ctx.imageSmoothingEnabled = true;
  if (gesturing && cache && cache.log === logF && now - cache.at < 90) {
    const W = off.width, H = off.height, ct = cache.t1 - cache.t0, cf = fd(cache.f1) - fd(cache.f0);
    const sx = (V.t0 - cache.t0) / ct * W, sw = (V.t1 - V.t0) / ct * W, sy = (fd(cache.f1) - fd(V.f1)) / cf * H, sh = (fd(V.f1) - fd(V.f0)) / cf * H;
    ctx.save(); ctx.beginPath(); ctx.rect(P.l, P.t, P.w, P.h); ctx.clip();
    ctx.drawImage(off, P.l - sx * P.w / sw, P.t - sy * P.h / sh, W * P.w / sw, H * P.h / sh); ctx.restore();
  } else {
    renderTo(off, offx, Math.max(1, Math.round(P.w * sc)), Math.max(1, Math.round(P.h * sc)), V.t0, V.t1, V.f0, V.f1);
    cache = { ...V, log: logF, at: now };
    ctx.drawImage(off, P.l, P.t, P.w, P.h);
    if (gesturing) req();
  }
  // grid + labels
  ctx.font = (narrow ? 11 : 12) + 'px Figtree,sans-serif'; ctx.lineWidth = 1;
  ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
  for (const f of fTicks(narrow ? 5 : 8)) { const y = py(f); ctx.strokeStyle = 'rgba(255,255,255,.16)'; ctx.beginPath(); ctx.moveTo(P.l, y); ctx.lineTo(P.l + P.w, y); ctx.stroke(); ctx.fillStyle = '#c3cad5'; ctx.fillText(fHz(f), P.l - 5, Math.max(P.t + 6, Math.min(y, P.t + P.h - 6))); }
  ctx.textAlign = 'center'; ctx.textBaseline = 'top';
  const st = niceStep(V.t1 - V.t0, narrow ? 4 : 8);
  for (let t = Math.ceil(V.t0 / st) * st; t <= V.t1 + 1e-9; t += st) { const x = px(t); ctx.strokeStyle = 'rgba(255,255,255,.10)'; ctx.beginPath(); ctx.moveTo(x, P.t); ctx.lineTo(x, P.t + P.h); ctx.stroke(); ctx.fillStyle = '#c3cad5'; ctx.fillText(fT(t, st), Math.min(Math.max(x, P.l + 16), P.l + P.w - 16), P.t + P.h + 5); }
  ctx.save(); ctx.beginPath(); ctx.rect(P.l, P.t, P.w, P.h); ctx.clip();
  if (tapT != null) {
    ctx.strokeStyle = 'rgba(255,255,255,.85)'; ctx.setLineDash([4, 4]);
    const x = px(tapT), y = py(tapF); ctx.beginPath(); ctx.moveTo(x, P.t); ctx.lineTo(x, P.t + P.h); ctx.moveTo(P.l, y); ctx.lineTo(P.l + P.w, y); ctx.stroke(); ctx.setLineDash([]);
    ctx.strokeStyle = '#fff'; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(x, y, 6, 0, 7); ctx.stroke(); ctx.lineWidth = 1;
  }
  if (S && S.joins && S.joins.length) {   // where a cut joined two parts
    ctx.strokeStyle = 'rgba(120,255,170,.9)'; ctx.lineWidth = 1.5; ctx.setLineDash([6, 5]); ctx.beginPath();
    for (const t of S.joins) { const x = px(t); ctx.moveTo(x, P.t); ctx.lineTo(x, P.t + P.h); }
    ctx.stroke(); ctx.setLineDash([]); ctx.lineWidth = 1;
  }
  if (sel) { const x0 = px(sel.a), x1 = px(sel.b); ctx.fillStyle = 'rgba(91,147,255,.22)'; ctx.fillRect(x0, P.t, x1 - x0, P.h); ctx.strokeStyle = '#5b93ff'; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(x0, P.t); ctx.lineTo(x0, P.t + P.h); ctx.moveTo(x1, P.t); ctx.lineTo(x1, P.t + P.h); ctx.stroke(); ctx.lineWidth = 1; }
  if (playT != null) { const x = px(playT); ctx.strokeStyle = '#ff4136'; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(x, P.t); ctx.lineTo(x, P.t + P.h); ctx.stroke(); }
  if (g && g.k === 'pinch') {
    const s = g.ux ? '↔ 時間方向' : '↕ 周波数方向';
    ctx.font = '600 15px Figtree,"Noto Sans JP",sans-serif'; const tw = ctx.measureText(s).width + 24, cx = P.l + P.w / 2;
    ctx.fillStyle = 'rgba(20,24,32,.8)'; ctx.beginPath(); ctx.roundRect ? ctx.roundRect(cx - tw / 2, P.t + 56, tw, 34, 17) : ctx.rect(cx - tw / 2, P.t + 56, tw, 34); ctx.fill();
    ctx.fillStyle = '#eef1f5'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillText(s, cx, P.t + 73);
  }
  if (box) { const x = Math.min(box.a.x, box.b.x), y = Math.min(box.a.y, box.b.y), bw = Math.abs(box.b.x - box.a.x), bh = Math.abs(box.b.y - box.a.y); ctx.fillStyle = 'rgba(91,147,255,.18)'; ctx.strokeStyle = '#5b93ff'; ctx.lineWidth = 1.5; ctx.fillRect(x, y, bw, bh); ctx.strokeRect(x, y, bw, bh); }
  ctx.restore();
  $('empty').hidden = !!(S && S.frames);
  drawOv(); inputs();
}
function drawOv() {
  const [w, h] = fit(ov, octx);
  const now = performance.now();
  if (dirtyOv && (!isLive() || now - lastOv > 300)) { renderTo(ovOff, ovOffx, Math.max(1, Math.round(w)), Math.max(1, Math.round(h)), 0, Math.max(dur(), 0.05), V.f0, V.f1); dirtyOv = false; lastOv = now; }
  octx.drawImage(ovOff, 0, 0, w, h);
  if (!S || !S.frames) return;
  const D = Math.max(dur(), 0.05), l = V.t0 / D * w, r = V.t1 / D * w;
  octx.fillStyle = 'rgba(5,6,10,.55)'; octx.fillRect(0, 0, l, h); octx.fillRect(r, 0, w - r, h);
  octx.strokeStyle = '#5b93ff'; octx.lineWidth = 2; octx.strokeRect(l + 1, 1, Math.max(2, r - l - 2), h - 2);
  if (S.joins) { octx.fillStyle = 'rgba(120,255,170,.9)'; for (const t of S.joins) octx.fillRect(t / D * w - 1, 0, 2, h); }
  if (sel) { octx.fillStyle = 'rgba(91,147,255,.45)'; octx.fillRect(sel.a / D * w, 0, Math.max(2, (sel.b - sel.a) / D * w), h); }
  if (playT != null) { octx.fillStyle = '#ff4136'; octx.fillRect(playT / D * w - 1, 0, 2, h); }
}
function inputs() {
  if (document.activeElement !== $('fMin')) $('fMin').value = Math.round(V.f0);
  if (document.activeElement !== $('fMax')) $('fMax').value = Math.round(V.f1);
}
let raf = 0; const req = () => { if (!raf) raf = requestAnimationFrame(() => { raf = 0; draw(); }); };

// ---------------- readout ----------------
function readout() {
  const el = $('read'); el.textContent = '';
  const items = readItems();
  if (!items) { return; }
  for (const [k2, v] of items) { const s = document.createElement('span'), a = document.createElement('span'), bb = document.createElement('b'); a.className = 'k'; a.textContent = k2; bb.textContent = v; s.append(a, bb); el.append(s); }
}
function readItems() {
  if (tapT == null || !S || !S.frames) return null;
  const k = Math.max(0, Math.min(S.frames - 1, Math.round((tapT * S.sr - S.N / 2) / S.hop)));
  const b = Math.max(0, Math.min(S.bins - 1, Math.round(tapF / binHz())));
  const o = k * S.bins; let pb = Math.max(0, Math.round(V.f0 / binHz())), pm = -1;
  for (let i = pb, e = Math.min(S.bins - 1, Math.round(V.f1 / binHz())); i <= e; i++) if (S.spec[o + i] > pm) { pm = S.spec[o + i]; pb = i; }
  return [['時刻', tapT.toFixed(3) + ' 秒'], ['周波数', Math.round(tapF) + ' Hz'], ['強さ', q2db(S.spec[o + b]).toFixed(0) + ' dB'], ['この時刻のピーク', Math.round(pb * binHz()) + ' Hz']];
}

// ---------------- recording ----------------
let actx = null, stream = null, node = null, srcNode = null, monOn = false, wake = null;
// monitor path: mic → volume → limiter (no harsh clipping) → on/off → earphones
let mGain = null, mSw = null, monPeak = 0;
// input diagnostics: level and clipping
let lvPeak = 0, lvClip = 0, lvRecent = 0;
// the number beside 「レベル」 is the highest level of the last 0.5 s, renewed every 0.5 s (a number that changes every frame cannot be read)
const LV_EVERY = 500;
let lvHalf = 0, lvShown = 0, lvAt = 0;
const CLIP = 0.98;
const WORKLET = `class Cap extends AudioWorkletProcessor{constructor(){super();this.b=new Float32Array(2048);this.n=0}process(i){const c=i[0]&&i[0][0];if(c){for(let k=0;k<c.length;k++){this.b[this.n++]=c[k];if(this.n===this.b.length){this.port.postMessage(this.b.slice(0));this.n=0}}}return true}}registerProcessor('cap',Cap);`;
// level meter: bar = current level (linear, same % as the text), line = peak hold, lamp = clipping occurred
let mHold = 0, mHoldT = 0;
function drawMeter(v) {
  const now = performance.now();
  if (v >= mHold || now - mHoldT > 1500) { mHold = v; mHoldT = now; }
  $('mCover').style.width = (100 - Math.min(100, v * 100)) + '%';
  $('mPeak').style.left = 'calc(' + Math.min(100, mHold * 100) + '% - 3px)';
  $('mClip').classList.toggle('on', lvClip > 0);
}
function setStatus(html) { $('status').innerHTML = html; }
const LOCKED = ['dur', 'fft', 'bPlay', 'bSave', 'bSaveView', 'bShot', 'bShot2', 'file', 'bOpen'];
const LIVE_SECS = 60;   // rolling buffer while the mic is on but not recording
let keptS = null;       // the last recording, shown again when the mic is turned off without recording
function onSamples(buf) {
  if (!isLive()) return;
  if (state === 'live' && S.samples.length - S.len < buf.length) dropOldest();
  const room = S.samples.length - S.len, n = Math.min(room, buf.length);
  for (let i = 0; i < n; i++) { const x = Math.abs(buf[i]); if (x > lvRecent) lvRecent = x; if (x > lvHalf) lvHalf = x; if (x >= CLIP) lvClip++; }
  S.samples.set(buf.subarray(0, n), S.len); S.len += n;
  computeFrames(); dirtyOv = true;
  if (state === 'rec' && S.len >= S.samples.length) stopRec();
}
// live buffer full: forget the older half (a whole number of FFT hops, so frames stay aligned)
function dropOldest() {
  const df = Math.max(1, Math.floor(S.len / 2 / S.hop)), ds = df * S.hop;
  S.samples.copyWithin(0, ds, S.len); S.len -= ds;
  S.spec.copyWithin(0, df * S.bins, S.frames * S.bins); S.frames = Math.max(0, S.frames - df);
}
function liveStore() { return newStore(actx.sampleRate, Math.round(LIVE_SECS * actx.sampleRate), +$('fft').value); }
function resetLevels() { lvPeak = 0; lvClip = 0; lvRecent = 0; lvHalf = 0; lvShown = 0; lvAt = performance.now(); mHold = 0; drawMeter(0); }
// turn the mic input on: live voiceprint + level meter, nothing is kept until recording starts
async function micOn() {
  stopPlay();
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) { setStatus('このブラウザではマイクが使えません。HTTPS のページで開いてください。'); return false; }
  try {
    stream = await navigator.mediaDevices.getUserMedia({ audio: { echoCancellation: false, noiseSuppression: false, autoGainControl: false, channelCount: 1 } });
  } catch (e) { setStatus('マイクを使えませんでした（' + (e.name === 'NotAllowedError' ? '許可されていません' : e.message) + '）'); return false; }
  actx = new (window.AudioContext || window.webkitAudioContext)();
  await actx.resume();
  keptS = S && S.len && state === 'idle' ? S : keptS;
  dropTrims();
  S = liveStore();
  srcNode = actx.createMediaStreamSource(stream);
  const sink = actx.createGain(); sink.gain.value = 0; sink.connect(actx.destination);
  try {
    const url = URL.createObjectURL(new Blob([WORKLET], { type: 'application/javascript' }));
    await actx.audioWorklet.addModule(url);
    node = new AudioWorkletNode(actx, 'cap', { numberOfInputs: 1, numberOfOutputs: 1, channelCount: 1, channelCountMode: 'explicit' });
    node.port.onmessage = e => onSamples(e.data);
  } catch (e) {
    node = actx.createScriptProcessor(2048, 1, 1);
    node.onaudioprocess = e => onSamples(new Float32Array(e.inputBuffer.getChannelData(0)));
  }
  srcNode.connect(node); node.connect(sink);
  mGain = actx.createGain(); mGain.gain.value = monGainVal();
  const lim = actx.createDynamicsCompressor();
  lim.threshold.value = -6; lim.knee.value = 3; lim.ratio.value = 20; lim.attack.value = 0.002; lim.release.value = 0.15;
  mSw = actx.createGain(); mSw.gain.value = monOn ? 1 : 0;
  srcNode.connect(mGain); mGain.connect(lim); lim.connect(mSw); mSw.connect(actx.destination);
  try { wake = await navigator.wakeLock?.request('screen'); } catch (e) { wake = null; }
  state = 'live'; tapT = null; playT = null; sel = null; selUI(); readout(); fmtNote();
  if (V.f1 > nyq()) V.f1 = nyq();
  $('meter').hidden = false; resetLevels();
  $('bMic').setAttribute('aria-pressed', true); $('bMic').textContent = 'マイク入力停止';
  for (const id of LOCKED) $(id).disabled = id !== 'dur';   // duration can still be chosen until recording starts
  loopLive();
  return true;
}
function closeMic() {
  try { srcNode.disconnect(); node.disconnect(); } catch (e) {}
  try { stream.getTracks().forEach(t => t.stop()); } catch (e) {}
  try { actx.close(); } catch (e) {} actx = null; srcNode = null; node = null; mGain = null; mSw = null; monPeak = 0;
  try { wake && wake.release(); } catch (e) {}
  $('meter').hidden = true;
  $('bMic').setAttribute('aria-pressed', false); $('bMic').textContent = 'マイク入力開始'; $('bMic').disabled = false;
  for (const id of LOCKED) $(id).disabled = false;
}
// mic off without recording: go back to the last recording (if any)
function micOff() {
  if (state !== 'live') return;
  state = 'idle'; closeMic();
  S = keptS; keptS = null; hist = []; tapT = null;
  if (S) { fullTime(); clampV(); setStatus('マイク入力を停止しました。前回の録音を表示しています。'); }
  else { for (const id of ['bPlay', 'bSave', 'bSaveView', 'bShot', 'bShot2']) $(id).disabled = true; setStatus('マイク入力を停止しました。'); }
  dirtyOv = true; readout(); fmtNote(); draw();
}
// start saving from now on (turns the mic on first if needed)
async function startRec() {
  if (state === 'idle' && !(await micOn())) return;
  if (state !== 'live') return;
  S = newStore(actx.sampleRate, Math.round(+$('dur').value * actx.sampleRate), +$('fft').value);
  keptS = null; hist = []; resetLevels(); $('saveName').value = '';   // a new recording starts without a name
  state = 'rec';
  $('bMic').disabled = true; $('dur').disabled = true;
  $('bRec').classList.add('on'); $('bRec').querySelector('span').textContent = '録音停止';
}
function loopLive() {
  if (!isLive()) return;
  const D = S.samples.length / S.sr, t = S.len / S.sr, win = Math.min(D, liveWin);
  V.t1 = Math.max(win, t); V.t0 = V.t1 - win;
  if (lvRecent > lvPeak) lvPeak = lvRecent;
  monPeak = Math.max(lvRecent, monPeak * 0.995);
  if (mGain && $('vol').value === 'auto') { const g = monGainVal(), c = mGain.gain.value; mGain.gain.setTargetAtTime(g, actx.currentTime, g < c ? 0.03 : 0.8); }
  const now = performance.now();
  if (now - lvAt >= LV_EVERY) { lvShown = lvHalf; lvHalf = 0; lvAt = now; }
  const pct = Math.round(lvShown * 100); drawMeter(lvRecent); lvRecent *= 0.9;
  const lv = '　レベル ' + pct + '%' + (lvClip ? '　<b style="color:#e33">音割れ ' + lvClip + '</b>' : '');
  setStatus(state === 'rec' ? '<b>録音中</b> ' + t.toFixed(1) + ' / ' + D + ' 秒' + lv : '<b>マイク入力中</b>（まだ録音していません）' + lv);
  draw(); requestAnimationFrame(loopLive);
}
function stopRec() {
  if (state !== 'rec') return;
  state = 'idle'; closeMic();
  computeFrames();
  $('bRec').classList.remove('on'); $('bRec').querySelector('span').textContent = '録音開始';
  fullTime(); clampV(); dirtyOv = true;
  if ($('autoB').checked) autoLevel();
  setStatus('録音 ' + dur().toFixed(1) + ' 秒。指で広げて拡大できます。<br><small>最大レベル ' + Math.round(lvPeak * 100) + '%' + (lvClip ? '・<b style="color:#e33">音割れあり（' + lvClip + ' サンプル。入力の音量を下げてください）</b>' : '・音割れなし') + '</small>');
  draw();
}

// re-analyse whole recording (FFT size change / file load)
async function analyse(samples, len, sr, meta) {
  state = 'proc';
  dropTrims();   // a trim cannot be undone across a new analysis
  const old = S ? { f0: V.f0, f1: V.f1 } : null;
  S = newStore(sr, len, +$('fft').value); S.samples.set(samples.subarray(0, len)); S.len = len; if (meta) { S.at = meta.at; S.name = meta.name; S.edited = meta.edited || 0; S.joins = meta.joins || []; }
  while (computeFrames(300)) { setStatus('解析中 ' + Math.round(S.frames / S.capFrames * 100) + '%'); await new Promise(r => setTimeout(r, 0)); }
  state = 'idle';
  if (old) { V.f0 = old.f0; V.f1 = old.f1; }
  fullTime(); clampV(); dirtyOv = true; tapT = null; readout();
  for (const id of ['bPlay', 'bSave', 'bSaveView', 'bShot', 'bShot2']) $(id).disabled = false; selUI();
  if ($('autoB').checked) autoLevel();
  setStatus(dur().toFixed(1) + ' 秒（' + sr + ' Hz）'); fmtNote();
  resText(); draw();
}
function resText() { const N = +$('fft').value, sr = S ? S.sr : 48000; $('res').textContent = '周波数の細かさ 約' + (sr / N).toFixed(1) + ' Hz・時間の細かさ 約' + (N / 4 / sr * 1000).toFixed(0) + ' ms'; }

// ---------------- playback ----------------
let pctx = null, psrc = null, pgain = null, pStart = 0, pFrom = 0;
// playback volume: fixed % or "auto" = raise the loudest point of the recording to 90 % of full scale
function gainVal() {
  const v = $('vol').value; if (v !== 'auto') return +v;
  if (!S || !S.len) return 1;
  if (S.peakLen !== S.len) { let pk = 0; for (let i = 0; i < S.len; i++) { const x = Math.abs(S.samples[i]); if (x > pk) pk = x; } S.peak = pk; S.peakLen = S.len; }
  return S.peak > 0 ? Math.max(1, Math.min(30, 0.9 / S.peak)) : 1;
}
// monitor volume: fixed % as chosen, or "auto" = follow the last few seconds so they reach about half of full scale
function monGainVal() {
  const v = $('vol').value; if (v !== 'auto') return +v;
  return monPeak > 0.0005 ? Math.max(1, Math.min(30, 0.5 / monPeak)) : 30;
}
function startPlay() {
  if (!S || !S.len) return;
  pctx = pctx || new (window.AudioContext || window.webkitAudioContext)();
  pctx.resume();
  const buf = pctx.createBuffer(1, S.len, S.sr); buf.copyToChannel(S.samples.subarray(0, S.len), 0);
  psrc = pctx.createBufferSource(); psrc.buffer = buf; pgain = pctx.createGain(); pgain.gain.value = gainVal(); psrc.connect(pgain); pgain.connect(pctx.destination);
  pFrom = tapT != null ? tapT : (V.t0 > 0.01 ? V.t0 : 0);
  if (pFrom >= dur() - 0.01) pFrom = 0;
  if (sel) { if (!(tapT != null && tapT >= sel.a && tapT < sel.b)) pFrom = sel.a; psrc.start(0, pFrom, sel.b - pFrom); }
  else psrc.start(0, pFrom);
  pStart = pctx.currentTime;
  psrc.onended = () => { if (psrc) stopPlay(); };
  $('bPlay').textContent = '■ 停止';
  tickPlay();
}
function tickPlay() {
  if (!psrc) return;
  playT = pFrom + (pctx.currentTime - pStart);
  if (playT > V.t1 || playT < V.t0) { const w = V.t1 - V.t0; V.t0 = playT - w * 0.1; V.t1 = V.t0 + w; clampV(); }
  draw(); requestAnimationFrame(tickPlay);
}
function stopPlay() { if (psrc) { const s = psrc; psrc = null; try { s.stop(); } catch (e) {} } playT = null; $('bPlay').textContent = '▶ 再生'; req(); }

// ---------------- gestures ----------------
const ptr = new Map(); let g = null, lastTap = 0;
const loc = (e, el = cv) => { const r = el.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
cv.addEventListener('pointerdown', e => {
  cv.setPointerCapture(e.pointerId); ptr.set(e.pointerId, loc(e));
  const p = [...ptr.values()];
  if (p.length === 1) g = { k: 'one', s: p[0], v: { ...V }, moved: false };
  else if (p.length === 2) {
    const dx = Math.abs(p[0].x - p[1].x), dy = Math.abs(p[0].y - p[1].y);
    g = { k: 'pinch', dx: Math.max(dx, 30), dy: Math.max(dy, 30), ux: dx >= dy, uy: dx < dy, lw: liveWin, c: { x: (p[0].x + p[1].x) / 2, y: (p[0].y + p[1].y) / 2 }, v: { ...V } };
    box = null; gesturing = true; push();
  }
});
cv.addEventListener('pointermove', e => {
  if (!ptr.has(e.pointerId) || !g) return; ptr.set(e.pointerId, loc(e)); const p = [...ptr.values()];
  const rec = isLive();
  if (g.k === 'one' && p.length === 1) {
    const d = { x: p[0].x - g.s.x, y: p[0].y - g.s.y };
    if (!g.moved && Math.hypot(d.x, d.y) > 6) { g.moved = true; gesturing = true; g.ax = Math.abs(d.x) > Math.abs(d.y) * 2 ? 'x' : Math.abs(d.y) > Math.abs(d.x) * 2 ? 'y' : 'xy'; if (mode === 'pan') push(); }
    if (!g.moved) return;
    if (mode === 'box' && !rec) { box = { a: g.s, b: p[0] }; req(); return; }
    if (mode === 'sel' && !rec && S && S.len) { const t0 = Math.max(0, Math.min(dur(), tAt(g.s.x))), t1 = Math.max(0, Math.min(dur(), tAt(p[0].x))); sel = { a: Math.min(t0, t1), b: Math.max(t0, t1) }; selUI(); req(); return; }
    if (!rec && g.ax !== 'y') { const sx = (g.v.t1 - g.v.t0) / P.w; V.t0 = g.v.t0 - d.x * sx; V.t1 = g.v.t1 - d.x * sx; }
    if (g.ax !== 'x') { const a = fd(g.v.f0), b = fd(g.v.f1), sy = (b - a) / P.h; V.f0 = df(a + d.y * sy); V.f1 = df(b + d.y * sy); }
    clampV(); dirtyOv = true; req();
  } else if (g.k === 'pinch' && p.length === 2) {
    const dx = Math.max(Math.abs(p[0].x - p[1].x), 30), dy = Math.max(Math.abs(p[0].y - p[1].y), 30), c = { x: (p[0].x + p[1].x) / 2, y: (p[0].y + p[1].y) / 2 };
    if (g.ux && rec) { const D = S.samples.length / S.sr; liveWin = Math.max(0.5, Math.min(D, g.lw * g.dx / dx)); }
    else if (g.ux) {
      const k = g.dx / dx, ct = g.v.t0 + (g.c.x - P.l) / P.w * (g.v.t1 - g.v.t0), w = (g.v.t1 - g.v.t0) * k;
      V.t0 = ct - (c.x - P.l) / P.w * w; V.t1 = V.t0 + w;
    }
    if (g.uy) {
      const a = fd(g.v.f0), b = fd(g.v.f1), k = g.dy / dy, cf = b - (g.c.y - P.t) / P.h * (b - a), hh = (b - a) * k;
      const nb = cf + (c.y - P.t) / P.h * hh; V.f1 = df(nb); V.f0 = df(nb - hh);
    }
    clampV(); dirtyOv = true; req();
  }
});
function up(e) {
  if (!ptr.has(e.pointerId)) return; const p = ptr.get(e.pointerId); ptr.delete(e.pointerId);
  if (g && g.k === 'one' && !g.moved && !isLive()) {
    const now = Date.now();
    if (now - lastTap < 320) { lastTap = 0; push(); fullTime(); V.f0 = 0; V.f1 = Math.min(10000, nyq()); if (logF) V.f0 = LOGMIN; clampV(); tapT = null; dirtyOv = true; readout(); req(); }
    else { lastTap = now; if (p.x >= P.l && p.x <= P.l + P.w && p.y >= P.t && p.y <= P.t + P.h && S && S.frames) { tapT = Math.min(tAt(p.x), dur()); tapF = fAt(p.y); readout(); req(); } }
  } else if (g && g.k === 'one' && mode === 'box' && box) {
    const a = box.a, b = box.b; box = null;
    if (Math.abs(a.x - b.x) > 12 || Math.abs(a.y - b.y) > 12) {
      push();
      if (Math.abs(a.x - b.x) > 12) { const t0 = tAt(Math.min(a.x, b.x)), t1 = tAt(Math.max(a.x, b.x)); V.t0 = t0; V.t1 = t1; }
      if (Math.abs(a.y - b.y) > 12) { const f1 = fAt(Math.min(a.y, b.y)), f0 = fAt(Math.max(a.y, b.y)); V.f0 = f0; V.f1 = f1; }
      clampV(); dirtyOv = true;
    }
    req();
  }
  if (ptr.size === 0 && sel && sel.b - sel.a < 0.02) { sel = null; selUI(); req(); }
  if (ptr.size === 0) { g = null; if (gesturing) { gesturing = false; req(); } }
  else if (ptr.size === 1) { g = { k: 'one', s: [...ptr.values()][0], v: { ...V }, moved: true, ax: 'xy' }; }
}
cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
cv.addEventListener('wheel', e => {
  e.preventDefault(); const r = loc(e), k = Math.exp(e.deltaY * 0.0015);
  if (e.shiftKey) { const a = fd(V.f0), b = fd(V.f1), c = b - (r.y - P.t) / P.h * (b - a); V.f0 = df(c - (c - a) * k); V.f1 = df(c + (b - c) * k); dirtyOv = true; }
  else if (!isLive()) { const c = tAt(r.x); V.t0 = c - (c - V.t0) * k; V.t1 = c + (V.t1 - c) * k; }
  clampV(); req();
}, { passive: false });

// overview drag
let ovDrag = false;
function ovMove(e) { if (!S || isLive()) return; const r = ov.getBoundingClientRect(), c = (e.clientX - r.left) / r.width * dur(), w = V.t1 - V.t0; V.t0 = c - w / 2; V.t1 = c + w / 2; clampV(); req(); }
ov.addEventListener('pointerdown', e => { ov.setPointerCapture(e.pointerId); ovDrag = true; push(); ovMove(e); });
ov.addEventListener('pointermove', e => { if (ovDrag) ovMove(e); });
ov.addEventListener('pointerup', () => ovDrag = false); ov.addEventListener('pointercancel', () => ovDrag = false);

// ---------------- zoom buttons / fullscreen ----------------
function zoomT(k) {
  if (isLive()) { liveWin = Math.max(0.5, Math.min(S.samples.length / S.sr, liveWin * k)); return; }
  push(); const c = tapT != null && tapT >= V.t0 && tapT <= V.t1 ? tapT : (V.t0 + V.t1) / 2, w = (V.t1 - V.t0) * k;
  V.t0 = c - (c - V.t0) * k; V.t1 = V.t0 + w; clampV(); dirtyOv = true; req();
}
function zoomF(k) {
  push(); const a = fd(V.f0), b = fd(V.f1);
  // anchor: tapped frequency, otherwise the bottom edge (so the low band stays in view)
  const c = tapF != null && tapF >= V.f0 && tapF <= V.f1 ? fd(tapF) : a;
  V.f0 = df(c - (c - a) * k); V.f1 = df(c + (b - c) * k); clampV(); dirtyOv = true; req();
}
$('zT+').onclick = () => zoomT(0.5); $('zT-').onclick = () => zoomT(2);
$('zF+').onclick = () => zoomF(0.5); $('zF-').onclick = () => zoomF(2);
$('bFull').onclick = async () => {
  const on = !document.body.classList.contains('full');
  document.body.classList.toggle('full', on); $('bFull').setAttribute('aria-pressed', on);
  try { if (on && document.documentElement.requestFullscreen) await document.documentElement.requestFullscreen(); else if (!on && document.fullscreenElement) await document.exitFullscreen(); } catch (e) {}
  dirtyOv = true; req();
};
document.addEventListener('fullscreenchange', () => { if (!document.fullscreenElement && document.body.classList.contains('full')) { document.body.classList.remove('full'); $('bFull').setAttribute('aria-pressed', false); req(); } });

// ---------------- controls ----------------
$('bRec').onclick = () => state === 'rec' ? stopRec() : (state === 'idle' || state === 'live') && startRec();
$('bMic').onclick = () => state === 'live' ? micOff() : state === 'idle' && micOn();
$('bMon').onclick = () => {
  monOn = !monOn; $('bMon').setAttribute('aria-pressed', monOn);
  if (mSw) mSw.gain.setTargetAtTime(monOn ? 1 : 0, actx.currentTime, 0.02);
  if (monOn && !isLive()) setStatus('モニター：マイクに入った音をイヤホンに流します。マイク入力中と録音中に聞こえます。音量は「音量（再生・モニター）」で変えられます（自動は小さい音を持ち上げます）。ハウリングを防ぐためイヤホンを使ってください。');
};
$('bPlay').onclick = () => psrc ? stopPlay() : startPlay();
function setMode(m) { mode = m; $('mPan').setAttribute('aria-pressed', m === 'pan'); $('mBox').setAttribute('aria-pressed', m === 'box'); $('mSel').setAttribute('aria-pressed', m === 'sel'); }
$('mPan').onclick = () => setMode('pan'); $('mBox').onclick = () => setMode('box'); $('mSel').onclick = () => setMode('sel');
// 「一つ戻る」 goes back one step, newest first: a zoom or move, or a trim or cut (then the recording before it comes back)
$('bUndo').onclick = () => {
  const h = hist.pop(); if (!h) return;
  if (h.trim) { if (state !== 'idle') { hist.push(h); return; } undoTrim(h); return; }
  V = h; clampV(); dirtyOv = true; req();
};
$('bTrim').onclick = () => trimSel(); $('bCut').onclick = () => cutSel();
$('bAll').onclick = () => { push(); fullTime(); V.f0 = logF ? LOGMIN : 0; V.f1 = nyq(); clampV(); dirtyOv = true; req(); };
const PRESETS = [[0, 1000, '〜1k'], [0, 2000, '〜2k'], [0, 5000, '〜5k'], [0, 10000, '〜10k'], [0, Infinity, '全帯域']];
for (const [a, b, l] of PRESETS) {
  const bt = document.createElement('button'); bt.textContent = l;
  bt.onclick = () => { push(); V.f0 = logF ? LOGMIN : a; V.f1 = Math.min(b, nyq()); clampV(); dirtyOv = true; req(); };
  $('presets').append(bt);
}
$('bLog').onclick = () => { logF = !logF; $('bLog').setAttribute('aria-pressed', logF); if (logF && V.f0 < LOGMIN) V.f0 = LOGMIN; if (!logF && V.f0 <= LOGMIN) V.f0 = 0; clampV(); dirtyOv = true; req(); };
$('fApply').onclick = () => { const a = parseFloat($('fMin').value), b = parseFloat($('fMax').value); if (!isFinite(a) || !isFinite(b) || a === b) return; push(); V.f0 = Math.min(a, b); V.f1 = Math.max(a, b); clampV(); dirtyOv = true; req(); };
for (const id of ['fMin', 'fMax']) $(id).addEventListener('keydown', e => { if (e.key === 'Enter') { $('fApply').click(); e.target.blur(); } });
// moving a slider by hand turns the automatic adjustment off
for (const id of ['top', 'range']) $(id).addEventListener('input', () => { $('autoB').checked = false; buildLut(); save(); req(); });
// brightness from the visible part: the loudest 0.3 % of cells become the brightest colour
function autoLevel() {
  if (!S || !S.frames) return;
  const hist2 = new Uint32Array(256); let n = 0;
  const k0 = Math.max(0, Math.round((V.t0 * S.sr - S.N / 2) / S.hop)), k1 = Math.min(S.frames - 1, Math.round((V.t1 * S.sr - S.N / 2) / S.hop));
  const b0 = Math.max(0, Math.round(V.f0 / binHz())), b1 = Math.min(S.bins - 1, Math.round(V.f1 / binHz()));
  for (let k = k0; k <= k1; k++) for (let b = b0; b <= b1; b++) { hist2[S.spec[k * S.bins + b]]++; n++; }
  let acc = 0, q = 255; for (; q > 0; q--) { acc += hist2[q]; if (acc > n * 0.003) break; }
  const nv = Math.min(0, Math.max(-100, Math.round(q2db(q) + 3)));
  if (nv !== +$('top').value) { $('top').value = nv; buildLut(); req(); }
}
$('bAuto').onclick = () => { autoLevel(); save(); };
$('autoB').onchange = () => { save(); if ($('autoB').checked) autoLevel(); };
setInterval(() => { if ($('autoB').checked && !gesturing && state !== 'proc') autoLevel(); }, 2000);
$('fft').onchange = () => { resText(); save(); if (S && S.len && state === 'idle') analyse(S.samples, S.len, S.sr, { at: S.at, name: S.name, edited: S.edited, joins: S.joins }); };
$('dur').onchange = save;
$('vol').onchange = () => { save(); if (pgain) pgain.gain.value = gainVal(); if (mGain) mGain.gain.setTargetAtTime(monGainVal(), actx.currentTime, 0.05); };
$('volSave').onchange = save;
// ---------------- saving ----------------
const p2 = x => String(x).padStart(2, '0');
const stamp = d => `${d.getFullYear()}${p2(d.getMonth() + 1)}${p2(d.getDate())}-${p2(d.getHours())}${p2(d.getMinutes())}${p2(d.getSeconds())}`;
const when = d => `${d.getFullYear()}/${p2(d.getMonth() + 1)}/${p2(d.getDate())} ${p2(d.getHours())}:${p2(d.getMinutes())}:${p2(d.getSeconds())}`;
// file names start with the app name and the recording time, so they are easy to find in the Downloads folder
const PREFIX = '声紋ビューア_';
const clean = s => s.replace(/[\\/:*?"<>|\s]+/g, '_');
// the name typed beside 「保存」 (e.g. the bird) is added to every file saved from this recording
const tag = () => { const v = clean($('saveName').value.trim()); return v ? '_' + v : ''; };
const base0 = () => S.name && S.name.startsWith(PREFIX) ? clean(S.name) : PREFIX + stamp(S.at) + (S.name ? '_' + clean(S.name) : '');
const base = () => { const b = base0(), t = tag(); return t && !b.includes(t) ? b + t : b; };
const sec = t => t.toFixed(2);
function selUI() {
  $('selInfo').hidden = !sel; $('bSaveSel').disabled = !sel || state === 'rec';
  $('bTrim').disabled = $('bCut').disabled = !sel || state !== 'idle';
  if (sel) $('selTxt').textContent = sec(sel.a) + '〜' + sec(sel.b) + ' 秒（' + sec(sel.b - sel.a) + ' 秒）';
}
$('bSelClear').onclick = () => { sel = null; selUI(); req(); };
// trimming: keep only the selected time range, so the call fills the screen. The selection goes away.
// The cut is widened to whole FFT hops (a few ms), so all of the selection stays and the spectrogram
// is reused as it is (instant even for long recordings).
// The recording before each trim is kept in the same history as zooming, so 「一つ戻る」 brings it back.
const UNDO_TRIMS = 5;   // how many trims can be undone (each keeps a copy of the recording)
const dropTrims = () => { hist = hist.filter(h => !h.trim); };
function trimSel() {
  if (!sel || !S || !S.len || state !== 'idle') return;
  const old = S, hop = old.hop, N = old.N, D = dur();
  const i0 = Math.max(0, Math.min(old.len, Math.floor(sel.a * old.sr / hop) * hop));
  const i1 = sel.b >= D - 1e-6 ? old.len : Math.max(i0, Math.min(old.len, Math.ceil(sel.b * old.sr / hop) * hop));
  const len = i1 - i0;
  if (len < Math.max(N, Math.round(0.2 * old.sr))) { setStatus('選んだ範囲が短すぎて残せません。もう少し広く選んでください。'); return; }
  if (i0 === 0 && i1 === old.len) { sel = null; selUI(); req(); setStatus('全体が選ばれているので、そのままです。'); return; }
  stopPlay();
  const T = newStore(old.sr, len, N);
  T.at = old.at; T.name = old.name; T.edited = (old.edited || 0) + 1;
  T.samples.set(old.samples.subarray(i0, i1), 0); T.len = len;
  // every frame of the kept part is an old frame, moved earlier
  const from = i0 / hop, n = Math.max(0, Math.min(old.frames - from, T.capFrames));
  T.spec.set(old.spec.subarray(from * T.bins, (from + n) * T.bins), 0); T.frames = n;
  while (T.frames < T.capFrames && T.frames * hop + N <= T.len) { T.fft(T.samples, T.frames * hop, T.spec, T.frames * T.bins); T.frames++; }
  const a = i0 / old.sr, b = i1 / old.sr;
  T.joins = (old.joins || []).map(t => t - a).filter(t => t > 0.001 && t < len / old.sr - 0.001);
  keepEdit('trim', old);
  S = T; sel = null; tapT = null; selUI(); readout();
  fullTime(); clampV(); dirtyOv = true;
  setStatus(sec(a) + '〜' + sec(b) + ' 秒（' + sec(b - a) + ' 秒）だけを残しました。「一つ戻る」で元に戻せます。');
  draw();
}
// the recording before an edit goes into the undo history; only the last few edits can be undone,
// and the steps before the oldest of them go too
function keepEdit(kind, old) {
  hist.push({ trim: true, kind, S: old, V: { ...V }, sel: { ...sel } });
  const at = hist.reduce((a, h, i) => h.trim ? a.concat(i) : a, []);
  if (at.length > UNDO_TRIMS) hist = hist.slice(at[at.length - UNDO_TRIMS]);
}
// cutting: delete the selected time range and join the sound before and after it, e.g. the silence
// between two calls, so both can be zoomed and compared together. The selection goes away and the
// join is marked with a dashed line. The cut is widened to whole FFT hops (a few ms), so all of the
// selection goes; the spectrogram on both sides is reused and only the frames across the join are computed again.
function cutSel() {
  if (!sel || !S || !S.len || state !== 'idle') return;
  const old = S, hop = old.hop, N = old.N, D = dur();
  const i0 = Math.max(0, Math.min(old.len, Math.floor(sel.a * old.sr / hop) * hop));
  const i1 = sel.b >= D - 1e-6 ? old.len : Math.max(i0, Math.min(old.len, Math.ceil(sel.b * old.sr / hop) * hop));
  const L = i1 - i0, len = old.len - L;
  if (L <= 0) return;
  if (len < Math.max(N, Math.round(0.2 * old.sr))) { setStatus('全部（またはほとんど全部）は削除できません。残したい部分を外して選び直してください。'); return; }
  stopPlay();
  const T = newStore(old.sr, len, N);
  T.at = old.at; T.name = old.name; T.edited = (old.edited || 0) + 1;
  T.samples.set(old.samples.subarray(0, i0), 0); T.samples.set(old.samples.subarray(i1, old.len), i0); T.len = len;
  // frames entirely before the cut are unchanged
  const head = i0 >= N ? Math.min(old.frames, Math.floor((i0 - N) / hop) + 1) : 0;
  T.spec.set(old.spec.subarray(0, head * T.bins), 0); T.frames = head;
  const fill = until => { while (T.frames < until && T.frames < T.capFrames && T.frames * hop + N <= T.len) { T.fft(T.samples, T.frames * hop, T.spec, T.frames * T.bins); T.frames++; } };
  // frames that overlap the join are computed again
  fill(i0 / hop);
  // frames entirely after the cut are the old ones, moved earlier
  if (L % hop === 0 && T.frames === i0 / hop) {
    const from = (i0 + L) / hop, n = Math.min(old.frames - from, T.capFrames - T.frames);
    if (n > 0) { T.spec.set(old.spec.subarray(from * T.bins, (from + n) * T.bins), T.frames * T.bins); T.frames += n; }
  }
  fill(Infinity);
  const a = i0 / old.sr, b = i1 / old.sr, D2 = len / old.sr;
  T.joins = (old.joins || []).filter(t => t < a || t > b).map(t => t > b ? t - (b - a) : t);
  if (a > 0.001 && a < D2 - 0.001) T.joins.push(a);
  T.joins.sort((x, y) => x - y);
  keepEdit('cut', old);
  S = T; sel = null; tapT = null; selUI(); readout();
  clampV(); dirtyOv = true;
  setStatus(sec(a) + '〜' + sec(b) + ' 秒（' + sec(b - a) + ' 秒）を削除して前後をつなぎました。残り ' + dur().toFixed(1) + ' 秒。「一つ戻る」で元に戻せます。');
  draw();
}
// back to the recording before a trim or cut, with the range selected again
function undoTrim(t) {
  stopPlay(); S = t.S; V = { ...t.V }; sel = t.sel; tapT = null; selUI(); readout();
  clampV(); dirtyOv = true;
  setStatus((t.kind === 'cut' ? '削除' : 'トリミング') + 'を戻しました。' + dur().toFixed(1) + ' 秒');
  draw();
}
function wavBlob(t0, t1) {
  const i0 = Math.max(0, Math.floor(t0 * S.sr)), i1 = Math.min(S.len, Math.ceil(t1 * S.sr)), n = Math.max(0, i1 - i0);
  const b = new ArrayBuffer(44 + n * 2), v = new DataView(b), w = (o, s) => { for (let i = 0; i < s.length; i++) v.setUint8(o + i, s.charCodeAt(i)); };
  w(0, 'RIFF'); v.setUint32(4, 36 + n * 2, true); w(8, 'WAVE'); w(12, 'fmt '); v.setUint32(16, 16, true); v.setUint16(20, 1, true); v.setUint16(22, 1, true);
  v.setUint32(24, S.sr, true); v.setUint32(28, S.sr * 2, true); v.setUint16(32, 2, true); v.setUint16(34, 16, true); w(36, 'data'); v.setUint32(40, n * 2, true);
  const gk = $('volSave').checked ? gainVal() : 1;
  for (let i = 0; i < n; i++) { const s = Math.max(-1, Math.min(1, S.samples[i0 + i] * gk)); v.setInt16(44 + i * 2, s < 0 ? s * 0x8000 : s * 0x7fff, true); }
  return new Blob([b], { type: 'audio/wav' });
}
// never reuse a name: the same name makes Safari ask "download again?"
const usedNames = new Set();
function uniqueName(name) {
  const m = name.match(/^(.*?)(\.[^.]+)?$/), stem = m[1], ext = m[2] || '';
  let n = name, i = 2;
  while (usedNames.has(n)) n = stem + '_' + i++ + ext;
  usedNames.add(n); return n;
}
function download(blob, name, again) {
  if (!again) name = uniqueName(name);
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = name;
  document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 60000);
  setStatus('保存しました：' + name.replace(/[<>&]/g, ''));
  showSaved(name, !blob.type.startsWith('image'));
  if (!again) libAdd({ name, kind: blob.type.startsWith('image') ? 'image' : 'audio', type: blob.type, blob, at: Date.now() });
}

// ---------------- where the file went ----------------
const UA = navigator.userAgent;
const isIOS = /iPad|iPhone|iPod/.test(UA) || (/Macintosh/.test(UA) && navigator.maxTouchPoints > 1);
const isAndroid = /Android/.test(UA);
// step by step from the home screen, so nobody mistakes 「ファイル」 for a button inside this page
// the browser may ask before it really saves; until it is answered, nothing is in the folder
// browsers differ: some save at once, some show a notice, some ask first. Only the last needs a tap
const confirmNote = () => '<span class="confirm"><b>「ダウンロード」</b>（または「保存」）のボタンが出たときだけ、押してください。</span>';
const steps = a =>'<ol class="steps">' + a.map(s => '<li>' + s + '</li>').join('') + '</ol>';
// first choice for audio: the phone's own file picker (the same as 「端末の他の場所から開く」), which works on iPhone and Android alike
// and shows the Downloads folder; second choice: from the home screen into the phone's file app
function whereText(audio) {
  const home = 'このページを離れて、<b>ホーム画面</b>に戻ります', app = 'ホーム画面にある、<b>青いフォルダの絵の「ファイル」アプリ</b>を開きます';
  let note = '', path;
  if (isIOS && /CriOS/.test(UA)) path = [home, app, '画面の下の「ブラウズ」→「このiPhone内」→<b>「Chrome」</b>の中にあります'];
  else if (isIOS && /FxiOS/.test(UA)) path = [home, app, '画面の下の「ブラウズ」→「このiPhone内」→<b>「Firefox」</b>の中にあります'];
  else if (isIOS) { note = confirmNote(); path = [home, app, '画面の下の「ブラウズ」→「iCloud Drive」→<b>「ダウンロード」</b>の中にあります（ないときは「このiPhone内」→「ダウンロード」）']; }
  else if (isAndroid) { note = confirmNote(); path = [home, 'ホーム画面かアプリの一覧にある、<b>「ファイル」（または「Files」）アプリ</b>を開きます', '<b>「ダウンロード」</b>の中にあります']; }
  else return 'パソコンの<b>「ダウンロード」</b>フォルダに入っています。';
  const what = audio ? '音声' : '画像', ask = isIOS && !audio ? '（「写真」と「ファイル」を聞かれたら<b>「ファイル」</b>）' : '';
  return note + '見つけ方：下の<b>「端末の他の場所から開く」</b>を押すと、スマホのファイルを選ぶ画面が開きます' + ask + '。保存した' + what + 'はそこの「ダウンロード」などから選べます。'
    + '<br>または：' + steps(path);
}
let savedAudio = true;
// straight from the tap, as iPhone requires: audio opens in the viewer, an image is shown inside the app
$('savedPick').onclick = () => { $('saved').hidden = true; $(savedAudio ? 'file' : 'fileImg').click(); };
let savedTimer = 0;
function showSaved(name, audio) {
  $('savedName').textContent = name;
  $('savedWhere').innerHTML = whereText(audio) + 'このアプリの「保存した記録」からも開けます。';
  savedAudio = audio; $('savedPick').hidden = !(isIOS || isAndroid);
  $('saved').hidden = false;
  clearTimeout(savedTimer); savedTimer = setTimeout(() => $('saved').hidden = true, 30000);
}
$('savedClose').onclick = () => { $('saved').hidden = true; };
$('savedLib').onclick = () => { $('saved').hidden = true; openLib(); };

// ---------------- saved records (kept inside the app, IndexedDB) ----------------
const LIB_MAX = 60;   // the oldest are forgotten beyond this (the files in Downloads stay)
let dbP = null, libCount = 0;
function idb() {
  return dbP = dbP || new Promise((res, rej) => {
    const r = indexedDB.open('voiceprint-lib', 1);
    r.onupgradeneeded = () => r.result.createObjectStore('items', { keyPath: 'id', autoIncrement: true });
    r.onsuccess = () => res(r.result); r.onerror = () => { dbP = null; rej(r.error); };
  });
}
function store(mode, fn) {
  return idb().then(db => new Promise((res, rej) => {
    const t = db.transaction('items', mode), st = t.objectStore('items'); let out;
    const r = fn(st); if (r) r.onsuccess = () => out = r.result;
    t.oncomplete = () => res(out); t.onerror = () => rej(t.error); t.onabort = () => rej(t.error);
  }));
}
const libAll = () => store('readonly', st => st.getAll()).then(a => (a || []).sort((x, y) => y.id - x.id));
async function libAdd(item) {
  try {
    await store('readwrite', st => st.add(item));
    const all = await libAll();
    for (const old of all.slice(LIB_MAX)) await store('readwrite', st => st.delete(old.id));
    libCount = Math.min(all.length, LIB_MAX);
    try { navigator.storage && navigator.storage.persist && navigator.storage.persist(); } catch (e) {}
  } catch (e) { /* private mode etc.: the download itself still worked */ }
}
libAll().then(a => { libCount = a.length; a.forEach(i => usedNames.add(i.name)); }).catch(() => {});

const kb = n => n >= 1048576 ? (n / 1048576).toFixed(1) + ' MB' : Math.max(1, Math.round(n / 1024)) + ' KB';
// share a saved record as the file itself (mail, Google Drive, LINE, AirDrop, Quick Share …), e.g. to move it to a PC.
// The browser's own ⋮ menu → 共有 only sends the page's address, so the list needs its own button.
// iPhone accepts navigator.share only straight from the tap, so the file is made without waiting first.
const libFile = it => new File([it.blob], it.name, { type: it.type || it.blob.type, lastModified: it.at });
function canShareFile(f) { try { return !!(navigator.share && navigator.canShare && navigator.canShare({ files: [f] })); } catch (e) { return false; } }
const shareOK = canShareFile(new File([''], 'a.mp3', { type: 'audio/mpeg' }));
async function shareItem(it) {
  try { await navigator.share({ files: [libFile(it)] }); }
  catch (e) {
    if (e.name === 'AbortError' || e.name === 'InvalidStateError') return;   // closed the share screen / already open
    $('lib').close(); download(it.blob, it.name, true);   // could not share: put it in Downloads instead, and say where
    setStatus('共有できなかったので、ダウンロードに保存しました：' + it.name.replace(/[<>&]/g, ''));
  }
}
let libUrl = null;
async function openLib() {
  $('libImg').hidden = true; if (libUrl) { URL.revokeObjectURL(libUrl); libUrl = null; }
  let items = [];
  try { items = await libAll(); } catch (e) {}
  libCount = items.length;
  const ul = $('libList'); ul.textContent = '';
  $('libEmpty').hidden = items.length > 0;
  $('libShareNote').hidden = !shareOK || !items.length;
  for (const it of items) {
    const li = document.createElement('li'), info = document.createElement('div'), nm = document.createElement('span'), sub = document.createElement('span');
    info.className = 'info'; nm.className = 'nm'; sub.className = 'sub';
    nm.textContent = (it.kind === 'image' ? '🖼 ' : '🎵 ') + it.name;
    sub.textContent = '保存 ' + when(new Date(it.at)) + '・' + kb(it.blob.size);
    info.append(nm, sub); li.append(info);
    const bt = (label, fn) => { const b = document.createElement('button'); b.textContent = label; b.onclick = fn; li.append(b); return b; };
    if (it.kind === 'audio') bt('開く', () => { $('lib').close(); loadFile(new File([it.blob], it.name, { type: it.type, lastModified: it.at })); });
    else bt('見る', () => { if (libUrl) URL.revokeObjectURL(libUrl); libUrl = URL.createObjectURL(it.blob); $('libImg').src = libUrl; $('libImg').hidden = false; $('libImg').scrollIntoView({ block: 'nearest' }); });
    bt('もう一度保存', () => { download(it.blob, it.name, true); });
    if (canShareFile(libFile(it))) bt('共有', () => shareItem(it));
    bt('削除', async () => { if (!confirm('「' + it.name + '」をこの一覧から消しますか？\n（ダウンロードに保存したファイルは消えません）')) return; try { await store('readwrite', st => st.delete(it.id)); } catch (e) {} openLib(); });
    ul.append(li);
  }
  if (!$('lib').open) { try { $('lib').showModal(); } catch (e) { $('lib').setAttribute('open', ''); } }
}
$('libClose').onclick = () => $('lib').close();
$('lib').addEventListener('close', () => { $('libImg').hidden = true; });
$('lib').addEventListener('click', e => { if (e.target === $('lib')) $('lib').close(); });   // tap outside to close
$('bLib').onclick = openLib;
// opening a file: show the app's own list first; with nothing saved yet, go straight to the phone's picker
// (decided without waiting, because iPhone only opens the picker straight from a tap)
$('bOpen').onclick = () => { if (libCount > 0) openLib(); else $('file').click(); };
$('libOther').onclick = () => { $('lib').close(); $('file').click(); };
// an image from anywhere on the phone, shown in the list's picture area (the viewer itself only reads audio)
$('libOtherImg').onclick = () => $('fileImg').click();
async function showPicked(f) {
  if (!f || !/^image\//.test(f.type || '')) { if (f) setStatus('画像ではないので表示できません。'); return; }
  await openLib();
  libUrl = URL.createObjectURL(f); $('libImg').src = libUrl; $('libImg').hidden = false; $('libImg').scrollIntoView({ block: 'nearest' });
}
$('fileImg').onchange = async e => { await showPicked(e.target.files[0]); e.target.value = ''; };
// MP3 encoder (vendor/lamejs.iife.js) is loaded only the first time an MP3 is saved
let lameP = null;
function loadLame() {
  if (window.lamejs) return Promise.resolve();
  return lameP = lameP || new Promise((res, rej) => {
    const s = document.createElement('script'); s.src = 'vendor/lamejs.iife.js';
    s.onload = res; s.onerror = () => { lameP = null; rej(new Error('MP3 変換の部品を読み込めませんでした')); };
    document.head.append(s);
  });
}
const MP3_RATES = [8000, 11025, 12000, 16000, 22050, 24000, 32000, 44100, 48000];
async function mp3Blob(t0, t1, kbps) {
  await loadLame();
  const i0 = Math.max(0, Math.floor(t0 * S.sr)), i1 = Math.min(S.len, Math.ceil(t1 * S.sr)), gk = $('volSave').checked ? gainVal() : 1;
  const enc = new lamejs.Mp3Encoder(1, S.sr, kbps), CH = 1152 * 16, buf = new Int16Array(CH), out = [];
  let k = 0;
  for (let p = i0; p < i1; p += CH) {
    const n = Math.min(CH, i1 - p);
    for (let i = 0; i < n; i++) { const s = Math.max(-1, Math.min(1, S.samples[p + i] * gk)); buf[i] = s < 0 ? s * 0x8000 : s * 0x7fff; }
    const d = enc.encodeBuffer(n === CH ? buf : buf.subarray(0, n)); if (d.length) out.push(new Uint8Array(d));
    if (++k % 20 === 0) { setStatus('MP3 に変換中 ' + Math.round((p - i0) / (i1 - i0) * 100) + '%'); await new Promise(r => setTimeout(r, 0)); }
  }
  const e = enc.flush(); if (e.length) out.push(new Uint8Array(e));
  return new Blob(out, { type: 'audio/mpeg' });
}
const AUDIO_BTNS = ['bSave', 'bSaveView', 'bSaveSel'];
async function saveAudio(t0, t1, whole) {
  if (!S || !S.len) return;
  const name = base() + (whole ? '' : `_${sec(t0)}-${sec(t1)}s`);
  let f = $('afmt').value;
  if (f !== 'wav' && !MP3_RATES.includes(S.sr)) f = 'wav';   // MP3 cannot hold this sample rate
  if (f === 'wav') { download(wavBlob(t0, t1), name + '.wav'); return; }
  const was = AUDIO_BTNS.map(id => $(id).disabled); AUDIO_BTNS.forEach(id => $(id).disabled = true);
  try { download(await mp3Blob(t0, t1, f === 'mp3-192' ? 192 : 128), name + '.mp3'); }
  catch (err) { setStatus('MP3 で保存できませんでした（' + String(err.message).replace(/[<>&]/g, '') + '）。詳細設定で WAV を選んでください。'); }
  finally { AUDIO_BTNS.forEach((id, i) => $(id).disabled = was[i]); selUI(); }
}
$('bSave').onclick = () => saveAudio(0, dur(), true);
$('bSaveView').onclick = () => saveAudio(Math.max(0, V.t0), Math.min(dur(), V.t1));
$('bSaveSel').onclick = () => sel && saveAudio(sel.a, sel.b);
const kHz = sr => +(sr / 1000).toFixed(sr % 1000 ? 1 : 0) + 'kHz';
// the rate this phone records at, known before the mic is turned on (a silent context is opened and closed at once)
let devSR = 0;
try { const t = new (window.AudioContext || window.webkitAudioContext)(); devSR = t.sampleRate; t.close(); } catch (e) {}
function fmtNote() {
  const sr = S && S.sr ? S.sr : actx ? actx.sampleRate : devSR, wl = 'WAV（無圧縮' + (sr ? '・' + kHz(sr) : '') + '）';
  $('afmt').querySelector('option[value=wav]').textContent = wl;
  const a = { 'mp3-128': 'MP3 128kbps', 'mp3-192': 'MP3 192kbps', wav: 'WAV' + (sr ? ' ' + kHz(sr) : '') }[$('afmt').value], i = $('ifmt').value === 'png' ? 'PNG' : 'JPEG';
  $('fmtNote').textContent = '音声は ' + a + '、画像は ' + i + ' で保存（詳細設定で変更）';
}
$('afmt').onchange = $('ifmt').onchange = () => { fmtNote(); save(); };

// screenshot: the visible spectrogram plus the numbers above it, as one JPEG (or PNG)
function shotBlob() {
  draw();
  const k = cv.width / cv.clientWidth, items = readItems(), lines = [];
  if (items) {
    const t = items.map(([a, b]) => a + ' ' + b);
    if (cv.clientWidth < 620) { lines.push({ t: t.slice(0, 2).join('　'), big: true }); lines.push({ t: t.slice(2).join('　'), big: true }); }
    else lines.push({ t: t.join('　'), big: true });
  }
  lines.push({ t: `表示 ${sec(V.t0)}〜${sec(V.t1)} 秒・${Math.round(V.f0)}〜${Math.round(V.f1)} Hz${logF ? '（対数目盛）' : ''}・FFT ${S.N}` });
  lines.push({ t: `録音 ${when(S.at)}・全長 ${sec(dur())} 秒・${S.sr} Hz` + (S.name ? '・' + S.name : '') + (S.edited ? '・編集済み（トリミング・削除）' : '') + (sel ? `・選択 ${sec(sel.a)}〜${sec(sel.b)} 秒` : '') });
  const pad = 12 * k, lh = 24 * k, head = pad * 2 + lh * lines.length;
  const c = document.createElement('canvas'); c.width = cv.width; c.height = cv.height + head;
  const x = c.getContext('2d'); x.fillStyle = '#05060a'; x.fillRect(0, 0, c.width, c.height);
  x.textBaseline = 'middle';
  lines.forEach((l, i) => { x.font = `${l.big ? 700 : 400} ${(l.big ? 16 : 13) * k}px Figtree,"Noto Sans JP",sans-serif`; x.fillStyle = l.big ? '#ffffff' : '#c3cad5'; x.fillText(l.t, pad, pad + lh * (i + 0.5), c.width - pad * 2); });
  x.drawImage(cv, 0, head);
  return new Promise(r => c.toBlob(r, imgType(), 0.92));
}
const imgType = () => $('ifmt').value === 'png' ? 'image/png' : 'image/jpeg';
const shotName = () => base() + `_${sec(V.t0)}-${sec(V.t1)}s` + ($('ifmt').value === 'png' ? '.png' : '.jpg');
async function saveShot() { if (!S || !S.frames) return; download(await shotBlob(), shotName()); }
$('bShot').onclick = saveShot; $('bShot2').onclick = saveShot;
// sharing (image or audio) is done from 「保存した記録」, the same way for both
async function loadFile(f) {
  if (!f) return;
  if (state !== 'idle') { setStatus('マイク入力中・録音中はファイルを開けません。先に止めてください。'); return; }
  stopPlay(); setStatus('読み込み中…');
  try {
    pctx = pctx || new (window.AudioContext || window.webkitAudioContext)();
    const ab = await pctx.decodeAudioData(await f.arrayBuffer());
    const n = ab.length, mono = new Float32Array(n);
    for (let c = 0; c < ab.numberOfChannels; c++) { const d = ab.getChannelData(c); for (let i = 0; i < n; i++) mono[i] += d[i] / ab.numberOfChannels; }
    if (V.f1 > ab.sampleRate / 2) V.f1 = ab.sampleRate / 2;
    sel = null; await analyse(mono, n, ab.sampleRate, { at: new Date(f.lastModified || Date.now()), name: f.name.replace(/\.[^.]+$/, '') });
  } catch (err) { setStatus('読み込めませんでした：' + String(err.message || '音声ファイルではないようです').replace(/[<>&]/g, '')); state = 'idle'; }
}
$('file').onchange = async e => { await loadFile(e.target.files[0]); e.target.value = ''; };
// drag & drop anywhere on the page (PC)
let dragN = 0;
const hasFiles = e => e.dataTransfer && [...e.dataTransfer.types].includes('Files');
addEventListener('dragenter', e => { if (!hasFiles(e)) return; e.preventDefault(); dragN++; document.body.classList.add('dropping'); });
addEventListener('dragover', e => { if (!hasFiles(e)) return; e.preventDefault(); e.dataTransfer.dropEffect = 'copy'; });
addEventListener('dragleave', e => { if (!hasFiles(e)) return; if (--dragN <= 0) { dragN = 0; document.body.classList.remove('dropping'); } });
addEventListener('drop', e => { if (!hasFiles(e)) return; e.preventDefault(); dragN = 0; document.body.classList.remove('dropping'); loadFile(e.dataTransfer.files[0]); });
addEventListener('keydown', e => {
  if (e.target.matches('input,select,textarea')) return;
  if (e.key === ' ' && S && S.len && state === 'idle') { e.preventDefault(); $('bPlay').click(); }
  if ((e.key === 'ArrowLeft' || e.key === 'ArrowRight') && state === 'idle') { const w = V.t1 - V.t0, s = (e.key === 'ArrowLeft' ? -1 : 1) * w * 0.15; V.t0 += s; V.t1 += s; clampV(); req(); }
});

// settings memory
function save() { try { localStorage.setItem('voiceprint-settings', JSON.stringify({ top: $('top').value, range: $('range').value, fft: $('fft').value, dur: $('dur').value, vol: $('vol').value, volSave: $('volSave').checked, afmt: $('afmt').value, ifmt: $('ifmt').value, autoB: $('autoB').checked })); } catch (e) {} }
try { const s = JSON.parse(localStorage.getItem('voiceprint-settings') || 'null'); if (s) for (const k of ['top', 'range', 'fft', 'dur', 'vol', 'afmt', 'ifmt']) if (s[k] != null) $(k).value = s[k]; if (s && s.volSave) $('volSave').checked = true; if (s && s.autoB === false) $('autoB').checked = false; } catch (e) {}

const ro = new ResizeObserver(() => { dirtyOv = true; req(); }); ro.observe($('chart')); ro.observe($('ovw'));
buildLut(); resText(); fmtNote(); V.t1 = +$('dur').value; draw();

// ---------------- feedback by mail ----------------
// a fixed subject (so the replies can be gathered by a Gmail filter) and a fixed set of headings
const FEEDBACK_TO = 'nakagawa.naohiro.ss@alumni.tsukuba.ac.jp';
const FEEDBACK_SUBJECT = '【声紋ビューア】意見・不具合';
function deviceText() {
  const os = isIOS ? 'iPhone / iPad' : isAndroid ? 'Android' : 'パソコン';
  const br = /CriOS|Chrome/.test(UA) && !/Edg/.test(UA) ? 'Chrome' : /FxiOS|Firefox/.test(UA) ? 'Firefox' : /Edg/.test(UA) ? 'Edge' : /Safari/.test(UA) ? 'Safari' : 'その他';
  return os + '・' + br;
}
$('bFeedback').onclick = () => {
  const body = [
    '■ 種類（どれかを残してください）：不具合 ／ 使いにくい ／ こうしてほしい ／ その他',
    '',
    '■ どの画面・ボタンで：',
    '',
    '■ 何をしたら：',
    '',
    '■ どうなった（または、どうしてほしい）：',
    '',
    '■ 写真：あればこのメールに付けてください（画面の写真や保存した声紋の画像）',
    '',
    '■ お名前：',
    '',
    '---- ここから下は自動で入ります。消さないでください ----',
    '使っている端末：' + deviceText(),
    '送った日時：' + new Date().toLocaleString('ja-JP'),
    'ブラウザの情報：' + UA,
  ].join('\n');
  location.href = 'mailto:' + FEEDBACK_TO + '?subject=' + encodeURIComponent(FEEDBACK_SUBJECT) + '&body=' + encodeURIComponent(body);
};
}
