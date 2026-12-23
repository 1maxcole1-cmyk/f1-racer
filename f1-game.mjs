import * as pc from 'playcanvas';

// =====================================================================
//  F1 RACER  -  full game in one script (track, car, physics, AI, HUD)
// =====================================================================

// ---------- small helpers ----------
function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
const lerp = (a, b, t) => a + (b - a) * t;
const RHO = 1.225, G = 9.81;
function fmtTime(t) { if (t == null || !isFinite(t)) return '-:--.---'; const m = Math.floor(t / 60); const s = t - m * 60; return m + ':' + (s < 10 ? '0' : '') + s.toFixed(3); }
function fmtDelta(d) { if (d == null || !isFinite(d)) return ''; return (d >= 0 ? '+' : '-') + Math.abs(d).toFixed(3); }
function hexToRgb(h) { const n = parseInt(h.replace('#', ''), 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; }

// ---------- mesh builder (vertex coloured, flat shaded) ----------
class MB {
constructor() { this.p = []; this.n = []; this.c = []; this.uv = []; this.i = []; }
get count() { return this.p.length / 3; }
_v(x, y, z, nx, ny, nz, col, u, v) { this.p.push(x, y + (this.yAdd || 0), z); this.n.push(nx, ny, nz); this.c.push(col[0], col[1], col[2], col[3] == null ? 255 : col[3]); this.uv.push(u || 0, v || 0); }
quad(a, b, c, d, col, uvs) {
// a,b,c,d counter-clockwise seen from the front
const ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2];
const vx = d[0] - a[0], vy = d[1] - a[1], vz = d[2] - a[2];
let nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
const l = Math.hypot(nx, ny, nz) || 1; nx /= l; ny /= l; nz /= l;
const s = this.count; const t = uvs || [[0, 0], [1, 0], [1, 1], [0, 1]];
this._v(a[0], a[1], a[2], nx, ny, nz, col, t[0][0], t[0][1]);
this._v(b[0], b[1], b[2], nx, ny, nz, col, t[1][0], t[1][1]);
this._v(c[0], c[1], c[2], nx, ny, nz, col, t[2][0], t[2][1]);
this._v(d[0], d[1], d[2], nx, ny, nz, col, t[3][0], t[3][1]);
this.i.push(s, s + 1, s + 2, s, s + 2, s + 3);
}
tri(a, b, c, col) {
const ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2];
const vx = c[0] - a[0], vy = c[1] - a[1], vz = c[2] - a[2];
let nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
const l = Math.hypot(nx, ny, nz) || 1; nx /= l; ny /= l; nz /= l;
const s = this.count;
this._v(a[0], a[1], a[2], nx, ny, nz, col); this._v(b[0], b[1], b[2], nx, ny, nz, col); this._v(c[0], c[1], c[2], nx, ny, nz, col);
this.i.push(s, s + 1, s + 2);
}
// axis aligned box (optionally rotated around Y by ry radians, around cx,cz)
box(cx, cy, cz, sx, sy, sz, col, ry) {
const hx = sx / 2, hy = sy / 2, hz = sz / 2;
const cs = Math.cos(ry || 0), sn = Math.sin(ry || 0);
const P = (x, y, z) => [cx + x * cs + z * sn, cy + y, cz - x * sn + z * cs];
const v = [P(-hx, -hy, -hz), P(hx, -hy, -hz), P(hx, hy, -hz), P(-hx, hy, -hz), P(-hx, -hy, hz), P(hx, -hy, hz), P(hx, hy, hz), P(-hx, hy, hz)];
this.quad(v[4], v[5], v[6], v[7], col); // +z
this.quad(v[1], v[0], v[3], v[2], col); // -z
this.quad(v[5], v[1], v[2], v[6], col); // +x
this.quad(v[0], v[4], v[7], v[3], col); // -x
this.quad(v[7], v[6], v[2], v[3], col); // +y
this.quad(v[0], v[1], v[5], v[4], col); // -y
}
// generic box from 8 corners: bottom 4 (ccw from above) then top 4
hexa(v, col, skipBottom) {
this.quad(v[0], v[1], v[5], v[4], col); this.quad(v[1], v[2], v[6], v[5], col);
this.quad(v[2], v[3], v[7], v[6], col); this.quad(v[3], v[0], v[4], v[7], col);
this.quad(v[4], v[5], v[6], v[7], col); if (!skipBottom) this.quad(v[3], v[2], v[1], v[0], col);
}
// cylinder along X axis
cylX(cx, cy, cz, r, len, seg, col, capCol) {
const h = len / 2;
for (let k = 0; k < seg; k++) {
const a0 = k / seg * Math.PI * 2, a1 = (k + 1) / seg * Math.PI * 2;
const y0 = Math.cos(a0) * r, z0 = Math.sin(a0) * r, y1 = Math.cos(a1) * r, z1 = Math.sin(a1) * r;
this.quad([cx - h, cy + y0, cz + z0], [cx - h, cy + y1, cz + z1], [cx + h, cy + y1, cz + z1], [cx + h, cy + y0, cz + z0], col);
if (capCol) {
this.tri([cx + h, cy, cz], [cx + h, cy + y0, cz + z0], [cx + h, cy + y1, cz + z1], capCol);
this.tri([cx - h, cy, cz], [cx - h, cy + y1, cz + z1], [cx - h, cy + y0, cz + z0], capCol);
}
}
}
// tube between two points (square-ish, 6 sides)
tube(a, b, r, col, seg, r2) {
const dx = b[0] - a[0], dy = b[1] - a[1], dz = b[2] - a[2]; const L = Math.hypot(dx, dy, dz) || 1;
const d = [dx / L, dy / L, dz / L]; r2 = r2 == null ? r : r2;
let up = Math.abs(d[1]) < 0.9 ? [0, 1, 0] : [1, 0, 0];
let u = [d[1] * up[2] - d[2] * up[1], d[2] * up[0] - d[0] * up[2], d[0] * up[1] - d[1] * up[0]]; const ul = Math.hypot(...u); u = u.map(x => x / ul);
const w = [d[1] * u[2] - d[2] * u[1], d[2] * u[0] - d[0] * u[2], d[0] * u[1] - d[1] * u[0]];
seg = seg || (r < 0.03 ? 8 : r < 0.2 ? 12 : 18); const base = this.count;
for (let k = 0; k <= seg; k++) {
const an = k / seg * Math.PI * 2, c = Math.cos(an), sn = Math.sin(an); const nx = u[0] * c + w[0] * sn, ny = u[1] * c + w[1] * sn, nz = u[2] * c + w[2] * sn;
this._v(a[0] + nx * r, a[1] + ny * r, a[2] + nz * r, nx, ny, nz, col, k / seg, 0);
this._v(b[0] + nx * r2, b[1] + ny * r2, b[2] + nz * r2, nx, ny, nz, col, k / seg, 1);
}
for (let k = 0; k < seg; k++) { const i0 = base + k * 2; this.i.push(i0, i0 + 2, i0 + 1, i0 + 1, i0 + 2, i0 + 3); }
}
sphere(cx, cy, cz, r, col, seg, sy) {
seg = Math.max(8, seg || 12); const rings = Math.ceil(seg / 2); sy = sy || 1; const base = this.count;
for (let j = 0; j <= rings; j++) { const t = j / rings * Math.PI; for (let k = 0; k <= seg; k++) { const p = k / seg * Math.PI * 2; const nx = Math.sin(t) * Math.cos(p), ny = Math.cos(t), nz = Math.sin(t) * Math.sin(p); this._v(cx + r * nx, cy + r * ny * sy, cz + r * nz, nx, ny, nz, col, k / seg, j / rings); } }
for (let j = 0; j < rings; j++) for (let k = 0; k < seg; k++) { const a = base + j * (seg + 1) + k, b2 = a + seg + 1; this.i.push(a, a + 1, b2, a + 1, b2 + 1, b2); }
}
// loft through sections {z, w (half width), y0 (bottom), y1 (top), ch (roundness 0..0.5)} along Z
// rounded-rectangle rings + spline interpolation between sections = smooth bodywork
loft(sections, col, xOff, capCol) {
xOff = xOff || 0; const CS = 5, SUB = 4;
const ring = (s) => {
const c = s.ch == null ? 0.35 : s.ch; const w = Math.max(0.002, s.w), h = Math.max(0.002, s.y1 - s.y0);
const rx = Math.min(w * 0.98, w * c * 2.2), ry = Math.min(h * 0.49, h * c * 1.6); const pts = [];
const corners = [[xOff - w + rx, s.y0 + ry, Math.PI], [xOff + w - rx, s.y0 + ry, Math.PI * 1.5], [xOff + w - rx, s.y1 - ry, 0], [xOff - w + rx, s.y1 - ry, Math.PI * 0.5]];
for (const [cx, cy, a0] of corners) for (let k = 0; k < CS; k++) { const a = a0 + k / CS * Math.PI / 2; pts.push([cx + Math.cos(a) * rx, cy + Math.sin(a) * ry, s.z]); }
return pts;
};
const cr = (p0, p1, p2, p3, t) => { const t2 = t * t, t3 = t2 * t; return 0.5 * ((2 * p1) + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t2 + (-p0 + 3 * p1 - 3 * p2 + p3) * t3); };
const S = sections, n = S.length; const lerpS = (k, t) => { const a = S[Math.max(0, k - 1)], b = S[k], c = S[k + 1], d = S[Math.min(n - 1, k + 2)]; const o = {}; for (const key of ['z', 'w', 'y0', 'y1']) o[key] = cr(a[key], b[key], c[key], d[key], t); const ca = b.ch == null ? 0.35 : b.ch, cb = c.ch == null ? 0.35 : c.ch; o.ch = ca + (cb - ca) * t; return o; };
const rings = []; for (let k = 0; k < n - 1; k++) for (let st = 0; st < SUB; st++) rings.push(ring(lerpS(k, st / SUB))); rings.push(ring(S[n - 1]));
const M = rings[0].length;
for (let r = 0; r < rings.length - 1; r++) { const A = rings[r], B = rings[r + 1]; for (let j = 0; j < M; j++) { const j2 = (j + 1) % M; this.quad(A[j], A[j2], B[j2], B[j], col); } }
if (capCol !== false) {
const cc = capCol || col; const f = rings[0], b = rings[rings.length - 1];
const cen = (R) => { let x = 0, y = 0; for (const p of R) { x += p[0]; y += p[1]; } return [x / R.length, y / R.length, R[0][2]]; };
const cf = cen(f), cbk = cen(b); for (let j = 0; j < M; j++) { const j2 = (j + 1) % M; this.tri(cf, f[j2], f[j], cc); this.tri(cbk, b[j], b[j2], cc); }
}
}
// airfoil element spanning x0..x1 (car-local, +z forward): leading edge at z0, chord, angle of attack, tip curl
wing(x0, x1, z0, y0, chord, th, aoa, col, opts) {
opts = opts || {}; const NP = 7, NX = opts.segs || 10, curl = opts.curl || 0, sweep = opts.sweep || 0, span = Math.max(Math.abs(x0), Math.abs(x1)) || 1;
const prof = []; for (let i = 0; i <= NP; i++) { const u = i / NP; prof.push([u, th * (Math.sqrt(u) * 1.3 - u * 1.1 + 0.08) + 0.04 * chord * u * (1 - u)]); }
for (let i = NP; i >= 0; i--) { const u = i / NP; prof.push([u, -th * 0.25 * (1 - u) + 0.04 * chord * u * (1 - u)]); }
const ca = Math.cos(aoa), sa = Math.sin(aoa); const loopAt = (x) => { const f = Math.abs(x) / span; const yc = y0 + curl * Math.pow(f, 4), zc = z0 - sweep * f * f; return prof.map(([u, t]) => { const zz = -u * chord, yy = t; return [x, yc + yy * ca - zz * sa, zc + zz * ca + yy * sa]; }); };
let prev = loopAt(x0); for (let k = 1; k <= NX; k++) { const cur = loopAt(x0 + (x1 - x0) * k / NX); for (let j = 0; j < prev.length - 1; j++) this.quad(prev[j], prev[j + 1], cur[j + 1], cur[j], col); prev = cur; }
}
// average normals of vertices that share a position (within maxAngle) -> smooth curved surfaces, sharp edges stay sharp
smoothNormals(maxAngleDeg) {
const cs = Math.cos(maxAngleDeg * Math.PI / 180), p = this.p, n = this.n, cnt = this.count, map = new Map();
for (let i = 0; i < cnt; i++) { const k = Math.round(p[i * 3] * 400) + ',' + Math.round(p[i * 3 + 1] * 400) + ',' + Math.round(p[i * 3 + 2] * 400); let a = map.get(k); if (!a) { a = []; map.set(k, a); } a.push(i); }
const out = n.slice();
for (const ids of map.values()) { if (ids.length < 2) continue; for (const i of ids) { let x = 0, y = 0, z = 0; for (const j of ids) { const d = n[i * 3] * n[j * 3] + n[i * 3 + 1] * n[j * 3 + 1] + n[i * 3 + 2] * n[j * 3 + 2]; if (d >= cs) { x += n[j * 3]; y += n[j * 3 + 1]; z += n[j * 3 + 2]; } } const l = Math.hypot(x, y, z) || 1; out[i * 3] = x / l; out[i * 3 + 1] = y / l; out[i * 3 + 2] = z / l; } }
this.n = out; return this;
}
toMesh(device, withUv) {
const m = new pc.Mesh(device);
const P = new Float32Array(this.p); if (HF_BUILD && !this.noHF) for (let i = 0; i < P.length; i += 3) P[i + 1] += hfSample(HF_BUILD, P[i], P[i + 2]);
m.setPositions(P);
m.setNormals(new Float32Array(this.n));
m.setColors32(new Uint8Array(this.c));
if (withUv) m.setUvs(0, new Float32Array(this.uv));
const idx = this.count > 65000 ? new Uint32Array(this.i) : new Uint16Array(this.i);
m.setIndices(idx);
m.update(pc.PRIMITIVE_TRIANGLES);
return m;
}
}

function makeMaterial(opts) {
const m = new pc.StandardMaterial();
m.diffuse = new pc.Color(1, 1, 1);
m.diffuseVertexColor = opts.vc !== false;
if (opts.map) { m.diffuseMap = opts.map; }
m.useMetalness = true;
m.metalness = opts.metal == null ? 0.0 : opts.metal;
m.gloss = opts.gloss == null ? 0.4 : opts.gloss;
if (opts.clearCoat) { m.clearCoat = 1; m.clearCoatGloss = 0.93; }
if (opts.emissive) { m.emissive = opts.emissive; m.emissiveIntensity = opts.emissiveIntensity || 1; }
if (opts.opacity != null && opts.opacity < 1) { m.opacity = opts.opacity; m.blendType = pc.BLEND_NORMAL; m.depthWrite = false; }
if (opts.cull !== true) { m.cull = pc.CULLFACE_NONE; m.twoSidedLighting = true; }
m.update();
return m;
}

function meshEntity(app, name, mb, mat, opts) {
opts = opts || {};
const e = new pc.Entity(name);
if (!mb.count) return e;
const mesh = mb.toMesh(app.graphicsDevice, !!opts.uv);
const mi = new pc.MeshInstance(mesh, mat);
e.addComponent('render', { meshInstances: [mi], castShadows: !!opts.castShadows, receiveShadows: opts.receiveShadows !== false });
return e;
}

// ---------- procedural textures ----------
function canvasTex(app, w, h, draw, repeat) {
const cv = document.createElement('canvas'); cv.width = w; cv.height = h;
const g = cv.getContext('2d'); draw(g, w, h);
const t = new pc.Texture(app.graphicsDevice, { width: w, height: h, format: pc.PIXELFORMAT_RGBA8, mipmaps: true, addressU: repeat ? pc.ADDRESS_REPEAT : pc.ADDRESS_CLAMP_TO_EDGE, addressV: repeat ? pc.ADDRESS_REPEAT : pc.ADDRESS_CLAMP_TO_EDGE, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR });
t.anisotropy = 8; t.setSource(cv);
return t;
}
function noiseFill(g, w, h, base, amp, seed) {
const r = mulberry32(seed); const img = g.createImageData(w, h);
for (let i = 0; i < w * h; i++) { const n = (r() - 0.5) * amp; img.data[i * 4] = clamp(base[0] + n, 0, 255); img.data[i * 4 + 1] = clamp(base[1] + n, 0, 255); img.data[i * 4 + 2] = clamp(base[2] + n, 0, 255); img.data[i * 4 + 3] = 255; }
g.putImageData(img, 0, 0);
}
function texAsphalt(app) {
return canvasTex(app, 512, 512, (g, w, h) => {
noiseFill(g, w, h, [66, 67, 70], 14, 7);
const r = mulberry32(3);
for (let i = 0; i < 2600; i++) { const l = r() < 0.5; g.fillStyle = 'rgba(' + (l ? '150,150,154' : '28,28,30') + ',' + (0.08 + r() * 0.14) + ')'; g.fillRect(r() * w, r() * h, 1, 1); }
const gr = g.createLinearGradient(0, 0, 0, h); gr.addColorStop(0, 'rgba(0,0,0,0)'); gr.addColorStop(0.3, 'rgba(0,0,0,0.05)'); gr.addColorStop(0.5, 'rgba(0,0,0,0.14)'); gr.addColorStop(0.7, 'rgba(0,0,0,0.05)'); gr.addColorStop(1, 'rgba(0,0,0,0)');
g.fillStyle = gr; g.fillRect(0, 0, w, h);
}, true);
}
function texGrass(app) {
const th = (typeof CUR_THEME !== 'undefined' && CUR_THEME) || {}; const base = (typeof GROUND_COLS !== 'undefined' && GROUND_COLS[th.ground]) || [74, 122, 52]; const sand = th.ground === 'sand';
if (th.ground === 'urban') return canvasTex(app, 512, 512, (g, w, h) => { noiseFill(g, w, h, base, 10, 13); g.strokeStyle = 'rgba(0,0,0,0.12)'; g.lineWidth = 2; for (let k = 0; k <= 8; k++) { g.beginPath(); g.moveTo(k * 64, 0); g.lineTo(k * 64, h); g.stroke(); g.beginPath(); g.moveTo(0, k * 64); g.lineTo(w, k * 64); g.stroke(); } const r = mulberry32(8); for (let i = 0; i < 40; i++) { g.fillStyle = 'rgba(0,0,0,' + (0.03 + r() * 0.05) + ')'; g.beginPath(); g.arc(r() * w, r() * h, 10 + r() * 40, 0, 7); g.fill(); } }, true);
return canvasTex(app, 512, 512, (g, w, h) => {
noiseFill(g, w, h, base, sand ? 12 : 10, 11);
if (!sand) { g.fillStyle = 'rgba(255,255,255,0.075)'; g.fillRect(0, 0, w / 2, h); }
const r = mulberry32(5); const dk = base.map(v => Math.round(v * 0.72)).join(','), lt = base.map(v => Math.min(255, Math.round(v * 1.25))).join(',');
for (let i = 0; i < 3000; i++) { g.fillStyle = 'rgba(' + (r() < 0.5 ? dk : lt) + ',0.18)'; g.fillRect(r() * w, r() * h, 1, sand ? 1 : 2 + r() * 2); }
}, true);
}
function texGravel(app) {
return canvasTex(app, 256, 256, (g, w, h) => {
noiseFill(g, w, h, [196, 180, 146], 26, 21);
const r = mulberry32(22); for (let i = 0; i < 1800; i++) { g.fillStyle = 'rgba(' + (r() < 0.5 ? '120,108,90' : '235,225,205') + ',0.5)'; g.fillRect(r() * w, r() * h, 1 + r() * 2, 1 + r() * 2); }
}, true);
}
function texCrowd(app) {
return canvasTex(app, 1024, 512, (g, w, h) => {
const r = mulberry32(9); const rows = 8, rh = h / rows; const shirts = ['#e10600', '#ffffff', '#1e41ff', '#ff8700', '#00d2be', '#ffd700', '#006f62', '#222222', '#f596c8', '#6a2bd9', '#2e7d32', '#e2622b', '#9e9e9e', '#c8102e'];
const skins = ['#f1c9a5', '#e0ac85', '#c68b59', '#8d5524', '#5c3a1e'], hair = ['#2b1d14', '#5a3a1a', '#c9a35e', '#111', '#7a4b2a', '#999'];
g.fillStyle = '#3a3d44'; g.fillRect(0, 0, w, h);
for (let row = 0; row < rows; row++) {
const y0 = row * rh; g.fillStyle = '#2a2c31'; g.fillRect(0, y0 + rh * 0.78, w, rh * 0.22);
for (let x = 4; x < w; x += 15 + r() * 6) {
if (r() < 0.08) continue; const sh = shirts[Math.floor(r() * shirts.length)]; const stand = r() < 0.25; const by = y0 + rh * (stand ? 0.36 : 0.48);
g.fillStyle = sh; g.beginPath(); g.moveTo(x - 7, y0 + rh * 0.86); g.lineTo(x - 6, by + 4); g.quadraticCurveTo(x, by - 2, x + 6, by + 4); g.lineTo(x + 7, y0 + rh * 0.86); g.fill();
g.fillStyle = skins[Math.floor(r() * skins.length)]; g.beginPath(); g.arc(x, by - 5, 5.2, 0, 7); g.fill();
g.fillStyle = hair[Math.floor(r() * hair.length)]; g.beginPath(); g.arc(x, by - 6.5, 5.4, Math.PI, 0); g.fill();
if (r() < 0.12) { g.fillStyle = shirts[Math.floor(r() * shirts.length)]; g.fillRect(x - 6, by - 13, 12, 3.5); }
if (stand && r() < 0.5) { g.strokeStyle = g.fillStyle = sh; g.lineWidth = 3; g.beginPath(); g.moveTo(x - 5, by + 3); g.lineTo(x - 9, by - 12); g.moveTo(x + 5, by + 3); g.lineTo(x + 9, by - 12); g.stroke(); }
if (r() < 0.035) { const fc = [['#e10600', '#fff', '#e10600'], ['#21468b', '#fff', '#ae1c28'], ['#009246', '#fff', '#ce2b37'], ['#000', '#dd0000', '#ffce00'], ['#ff8700', '#ff8700', '#fff']][Math.floor(r() * 5)]; g.fillStyle = '#ddd'; g.fillRect(x + 6, by - 26, 1.5, 30); for (let k = 0; k < 3; k++) { g.fillStyle = fc[k]; g.fillRect(x + 7.5, by - 26 + k * 5, 22, 5); } }
}
}
}, true);
}
const SPONSORS = [['VELOCITY OIL', '#0b2a6f', '#ffd400'], ['APEX TYRES', '#111111', '#ffffff'], ['NOVA ENERGY', '#e10600', '#ffffff'], ['ORBITAL', '#ffffff', '#1a1a1a'], ['SUMMIT BANK', '#00654a', '#ffffff'], ['TURBO COLA', '#ff7a00', '#111111'], ['PIXEL WATCH', '#4b1fa8', '#ffffff'], ['HELIX AIR', '#00a3e0', '#ffffff']];
function texSponsors(app) {
return canvasTex(app, 1024, 512, (g, W, H) => {
const h = H / SPONSORS.length;
SPONSORS.forEach(([t, bg, fg], k) => { g.fillStyle = bg; g.fillRect(0, k * h, W, h); g.fillStyle = fg; g.font = 'bold ' + Math.floor(h * 0.62) + 'px Arial Black, Arial'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(t, W / 2, k * h + h / 2 + 2); g.fillStyle = 'rgba(255,255,255,0.15)'; g.fillRect(0, k * h, W, 3); });
}, false);
}
function texTyres(app) {
return canvasTex(app, 256, 128, (g, W, H) => {
g.fillStyle = '#121212'; g.fillRect(0, 0, W, H);
for (let r = 0; r < 4; r++) for (let c = 0; c < 8; c++) { const x = c * 32 + 16 + (r % 2) * 16, y = r * 32 + 16; g.fillStyle = '#1d1d1d'; g.beginPath(); g.arc(x, y, 15, 0, 7); g.fill(); g.strokeStyle = '#2c2c2c'; g.lineWidth = 2; g.stroke(); g.fillStyle = '#060606'; g.beginPath(); g.arc(x, y, 6, 0, 7); g.fill(); }
g.fillStyle = 'rgba(30,60,200,0.85)'; g.fillRect(0, 0, W, 10); g.fillStyle = 'rgba(240,240,240,0.85)'; g.fillRect(0, H - 10, W, 10);
}, true);
}
function texFence(app) {
return canvasTex(app, 64, 64, (g, W, H) => {
g.clearRect(0, 0, W, H); g.strokeStyle = 'rgba(190,195,200,1)'; g.lineWidth = 2;
g.beginPath(); g.moveTo(0, 0); g.lineTo(W, H); g.moveTo(W, 0); g.lineTo(0, H); g.moveTo(-W / 2, 0); g.lineTo(W / 2, H); g.moveTo(W / 2, 0); g.lineTo(W * 1.5, H); g.moveTo(W / 2, 0); g.lineTo(-W / 2, H); g.moveTo(W * 1.5, 0); g.lineTo(W / 2, H); g.stroke();
}, true);
}
function texText(app, text, bg, fg, w, h) {
return canvasTex(app, w || 128, h || 128, (g, W, H) => {
g.fillStyle = bg; g.fillRect(0, 0, W, H);
g.fillStyle = fg; g.font = 'bold ' + Math.floor(H * 0.55) + 'px Arial'; g.textAlign = 'center'; g.textBaseline = 'middle';
g.fillText(text, W / 2, H / 2 + 2);
}, false);
}

// barrier atlas: rows = armco rail, concrete wall, TecPro blue, TecPro red
function texBarrier(app) {
return canvasTex(app, 512, 1024, (g, w, h) => {
const R4 = h / 4; const r = mulberry32(31);
// armco: galvanised W-beam bands
let gr = g.createLinearGradient(0, 0, 0, R4); gr.addColorStop(0, '#9aa0a6'); gr.addColorStop(0.18, '#e2e6ea'); gr.addColorStop(0.32, '#8d939a'); gr.addColorStop(0.5, '#c9ced3'); gr.addColorStop(0.68, '#8a9096'); gr.addColorStop(0.84, '#e0e4e8'); gr.addColorStop(1, '#8f959b'); g.fillStyle = gr; g.fillRect(0, 0, w, R4);
for (let i = 0; i < 60; i++) { g.fillStyle = 'rgba(80,70,60,' + (0.04 + r() * 0.08) + ')'; g.fillRect(r() * w, r() * R4, 2 + r() * 30, 1 + r() * 3); }
g.fillStyle = '#5c6268'; for (const x of [6, w / 2, w - 10]) { g.beginPath(); g.arc(x, R4 * 0.5, 4, 0, 7); g.fill(); }
// concrete wall with panel joint + scuffs + a painted stripe
g.fillStyle = '#c9c6bf'; g.fillRect(0, R4, w, R4); for (let i = 0; i < 2500; i++) { g.fillStyle = 'rgba(' + (r() < 0.5 ? '90,88,84' : '240,238,232') + ',0.12)'; g.fillRect(r() * w, R4 + r() * R4, 2, 2); }
g.fillStyle = 'rgba(0,0,0,0.35)'; g.fillRect(0, R4, 4, R4); g.fillRect(w - 3, R4, 3, R4);
for (let i = 0; i < 14; i++) { g.strokeStyle = 'rgba(30,30,30,' + (0.15 + r() * 0.25) + ')'; g.lineWidth = 1 + r() * 3; g.beginPath(); const y = R4 + R4 * (0.35 + r() * 0.5); g.moveTo(r() * w, y); g.lineTo(r() * w, y + (r() - 0.5) * 10); g.stroke(); }
g.fillStyle = '#d61f26'; g.fillRect(0, R4 + R4 * 0.82, w, R4 * 0.1); g.fillStyle = '#f2f2f2'; g.fillRect(0, R4 + R4 * 0.92, w, R4 * 0.08);
// TecPro blocks (blue / red) with white band and logo panel
for (const [row, col] of [[2, '#1f4fc4'], [3, '#d4202a']]) {
const y0 = row * R4; g.fillStyle = col; g.fillRect(0, y0, w, R4);
gr = g.createLinearGradient(0, y0, 0, y0 + R4); gr.addColorStop(0, 'rgba(255,255,255,0.18)'); gr.addColorStop(0.5, 'rgba(0,0,0,0)'); gr.addColorStop(1, 'rgba(0,0,0,0.3)'); g.fillStyle = gr; g.fillRect(0, y0, w, R4);
g.fillStyle = 'rgba(0,0,0,0.45)'; g.fillRect(0, y0, 5, R4); g.fillRect(w / 2 - 2, y0, 4, R4);
g.fillStyle = '#f4f4f4'; g.fillRect(0, y0 + R4 * 0.4, w, R4 * 0.16);
g.fillStyle = '#111'; g.font = '900 ' + Math.round(R4 * 0.12) + 'px Arial'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText('SAFETY', w * 0.25, y0 + R4 * 0.48); g.fillText('SAFETY', w * 0.75, y0 + R4 * 0.48);
}
}, true);
}

// ---------- terrain height field (elevation) ----------
let HF_BUILD = null, HF = null;
function hfSample(f, x, z) {
if (!f) return 0; let gx = (x - f.x0) / f.cell, gz = (z - f.z0) / f.cell; gx = Math.max(0, Math.min(f.nx - 1.001, gx)); gz = Math.max(0, Math.min(f.nz - 1.001, gz));
const ix = Math.floor(gx), iz = Math.floor(gz), fx = gx - ix, fz = gz - iz, d = f.data, n = f.nx; const i0 = iz * n + ix;
return (d[i0] * (1 - fx) + d[i0 + 1] * fx) * (1 - fz) + (d[i0 + n] * (1 - fx) + d[i0 + n + 1] * fx) * fz;
}
function hAt(x, z) { return hfSample(HF, x, z); }


// shared car model numbers (used by physics AND the AI / ideal-lap model)
const CAR = { mass: 800, ClA: 3.4, CdA: 1.18, muLat: 1.22, muLong: 1.3, muBrake: 1.15, power: 700000, vTop: 97, tracF: 0.78 }; // tuned so the ideal lap matches real F1 pole times // effective numbers measured from the player's physics car // tracF: rear-drive traction share (like the player's TC limit)


// =====================================================================
//  TRACK DATA (pure maths: centreline, racing line, corners, zones)
// =====================================================================
const DEFAULT_TRACK = {
name: 'Lakeside Grand Prix Circuit',
width: 14,
scale: 1.4,
pts: [
[-300, 0], [100, 0], [420, 0], [500, 25], [525, 90], [520, 190], [545, 270], [610, 350], [615, 425], [560, 460], [480, 440],
[380, 410], [300, 420], [225, 375], [150, 425], [75, 375], [0, 420], [-90, 470], [-200, 465], [-330, 410],
[-430, 385], [-470, 315], [-430, 255], [-380, 215], [-405, 160], [-360, 110], [-385, 50]
]
};

function resampleClosed(pts, spacing) {
const n = pts.length; const cum = [0];
for (let i = 1; i <= n; i++) { const a = pts[i - 1], b = pts[i % n]; cum.push(cum[i - 1] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
const L = cum[n]; const N = Math.max(8, Math.round(L / spacing)); const out = []; let j = 0;
for (let k = 0; k < N; k++) {
const d = k * L / N; while (cum[j + 1] < d) j++;
const a = pts[j], b = pts[(j + 1) % n]; const t = (d - cum[j]) / ((cum[j + 1] - cum[j]) || 1);
out.push([lerp(a[0], b[0], t), lerp(a[1], b[1], t)]);
}
return out;
}
function catmullClosed(pts) {
const n = pts.length; const dense = [];
for (let i = 0; i < n; i++) {
const p0 = pts[(i - 1 + n) % n], p1 = pts[i], p2 = pts[(i + 1) % n], p3 = pts[(i + 2) % n];
const seg = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]); const steps = Math.max(6, Math.ceil(seg / 1.5));
for (let s = 0; s < steps; s++) {
const t = s / steps, t2 = t * t, t3 = t2 * t;
const f = (a, b, c, d) => 0.5 * ((2 * b) + (-a + c) * t + (2 * a - 5 * b + 4 * c - d) * t2 + (-a + 3 * b - 3 * c + d) * t3);
dense.push([f(p0[0], p1[0], p2[0], p3[0]), f(p0[1], p1[1], p2[1], p3[1])]);
}
}
return dense;
}
function smoothClosed(c, iters) {
for (let it = 0; it < iters; it++) {
const n = c.length;
c = c.map((p, i) => { const a = c[(i - 1 + n) % n], b = c[(i + 1) % n]; return [(a[0] + 2 * p[0] + b[0]) / 4, (a[1] + 2 * p[1] + b[1]) / 4]; });
}
return c;
}

class TrackData {
constructor(def) {
if (def.reverse && def.pts) def = Object.assign({}, def, { pts: [def.pts[0]].concat(def.pts.slice(1).reverse()), reverse: false, reversed: true }); // the outline was drawn the wrong way round
this.def = def; this.name = def.name; this.width = def.width || 14; this.hw = this.width / 2;
let sc = def.scale || 1;
if (def.targetLen) { const d0 = catmullClosed(def.pts); let L0 = 0; for (let i = 0; i < d0.length; i++) { const a = d0[i], b = d0[(i + 1) % d0.length]; L0 += Math.hypot(b[0] - a[0], b[1] - a[1]); } sc = def.targetLen / L0 * 1.012; } this._sc = sc;
// split very long segments so the spline doesn't overshoot next to tight corners
const segs = def.pts.map((p, i) => { const q = def.pts[(i + 1) % def.pts.length]; return Math.hypot(q[0] - p[0], q[1] - p[1]); });
const med = segs.slice().sort((x, y) => x - y)[Math.floor(segs.length / 2)];
const P = []; def.pts.forEach((p, i) => { const q = def.pts[(i + 1) % def.pts.length]; const n = Math.max(1, Math.round(segs[i] / (med * 1.6))); for (let k = 0; k < n; k++) P.push([lerp(p[0], q[0], k / n), lerp(p[1], q[1], k / n)]); });
let c = catmullClosed(P.map(p => [p[0] * sc, p[1] * sc]));
c = resampleClosed(c, 1.0);
c = smoothClosed(c, def.smooth || 40);
this.ds = 2;
this.c = resampleClosed(c, this.ds);
this.N = this.c.length;
let L = 0; for (let i = 0; i < this.N; i++) { const a = this.c[i], b = this.c[(i + 1) % this.N]; L += Math.hypot(b[0] - a[0], b[1] - a[1]); }
this.length = L; this.ds = L / this.N;
this._frames();
this._racingLine();
this._profile();
this._corners();
this._zones();
}
idx(i) { const N = this.N; return ((i % N) + N) % N; }
_frames() {
const N = this.N; this.t = []; this.n = []; this.k = new Float32Array(N);
for (let i = 0; i < N; i++) {
const a = this.c[this.idx(i - 1)], b = this.c[this.idx(i + 1)];
let tx = b[0] - a[0], tz = b[1] - a[1]; const l = Math.hypot(tx, tz) || 1; tx /= l; tz /= l;
this.t.push([tx, tz]); this.n.push([tz, -tx]); // n = left normal (up x forward)
}
for (let i = 0; i < N; i++) {
const ta = this.t[this.idx(i - 2)], tb = this.t[this.idx(i + 2)], n = this.n[i];
this.k[i] = ((tb[0] - ta[0]) * n[0] + (tb[1] - ta[1]) * n[1]) / (4 * this.ds); // + = turning left
}
}
pointAt(i, off) { const c = this.c[i], n = this.n[i]; return [c[0] + n[0] * off, c[1] + n[1] * off]; }
_racingLine() {
const N = this.N, lim = this.hw - 1.6; const o = new Float32Array(N);
const P = (i) => this.pointAt(i, o[i]);
const passes = [[30, 60], [16, 80], [8, 120], [4, 120], [2, 80]];
for (const [K, iters] of passes) {
for (let it = 0; it < iters; it++) {
for (let i = 0; i < N; i++) {
const a = P(this.idx(i - K)), b = P(this.idx(i + K));
const mx = (a[0] + b[0]) / 2, mz = (a[1] + b[1]) / 2; const c = this.c[i], n = this.n[i];
const want = (mx - c[0]) * n[0] + (mz - c[1]) * n[1];
o[i] = clamp(lerp(o[i], want, 0.5), -lim, lim);
}
}
}
this.rlo = o;
// racing line curvature
this.rlp = []; for (let i = 0; i < N; i++) this.rlp.push(P(i));
this.rlk = new Float32Array(N);
for (let i = 0; i < N; i++) {
const a = this.rlp[this.idx(i - 4)], b = this.rlp[i], c = this.rlp[this.idx(i + 4)];
const ab = Math.hypot(b[0] - a[0], b[1] - a[1]), bc = Math.hypot(c[0] - b[0], c[1] - b[1]), ca = Math.hypot(a[0] - c[0], a[1] - c[1]);
const cross = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
this.rlk[i] = (2 * cross) / ((ab * bc * ca) || 1);
}
// distance step along racing line
this.rlds = new Float32Array(N);
for (let i = 0; i < N; i++) { const a = this.rlp[i], b = this.rlp[this.idx(i + 1)]; this.rlds[i] = Math.hypot(b[0] - a[0], b[1] - a[1]); }
}
// ideal speed profile on the racing line (car model shared with physics)
_profile() {
const N = this.N, C = CAR; const vmax = new Float32Array(N);
const kdf = 0.5 * RHO * C.ClA / C.mass, kdr = 0.5 * RHO * C.CdA / C.mass;
for (let i = 0; i < N; i++) {
const k = Math.max(Math.abs(this.rlk[this.idx(i - 1)]), Math.abs(this.rlk[i]), Math.abs(this.rlk[this.idx(i + 1)]));
const den = k - C.muLat * kdf;
vmax[i] = den <= 0 ? C.vTop : Math.min(C.vTop, Math.sqrt(C.muLat * G / den));
}
this.vLat = vmax;
const v = this.passes(vmax);
this.vIdeal = v;
let t = 0; for (let i = 0; i < N; i++) t += this.rlds[i] / Math.max(1, (v[i] + v[(i + 1) % N]) / 2);
this.idealLap = t;
}
// speed profile for a driver who can carry fraction k of the max cornering speed (accel/brake are full)
profileFor(k) { return this.passes(this.vLat.map(x => Math.min(x * k, CAR.vTop))); }
passes(vmax) {
const N = this.N, C = CAR; const kdf = 0.5 * RHO * C.ClA / C.mass, kdr = 0.5 * RHO * C.CdA / C.mass;
const v = Float32Array.from(vmax);
for (let pass = 0; pass < 2; pass++) {
for (let j = 0; j < 2 * N; j++) { // forward (accel)
const i = j % N, i1 = (i + 1) % N; const vi = v[i];
const aTrac = C.tracF * (G + kdf * vi * vi); const aPow = C.power / (C.mass * Math.max(vi, 5));
const a = Math.min(aTrac, aPow) - kdr * vi * vi;
const vn = Math.sqrt(Math.max(0, vi * vi + 2 * a * this.rlds[i]));
if (vn < v[i1]) v[i1] = vn;
}
for (let j = 2 * N; j > 0; j--) { // backward (braking)
const i = j % N, i0 = (i - 1 + N) % N; const vi = v[i];
const a = C.muBrake * (G + kdf * vi * vi) + kdr * vi * vi;
const vp = Math.sqrt(vi * vi + 2 * a * this.rlds[i0]);
if (vp < v[i0]) v[i0] = vp;
}
}
return v;
}
_corners() {
const N = this.N, th = 1 / 180; const inC = new Uint8Array(N);
for (let i = 0; i < N; i++) inC[i] = Math.abs(this.k[i]) > th ? 1 : 0;
// find a start index on a straight
let s0 = 0; for (let i = 0; i < N; i++) if (!inC[i]) { s0 = i; break; }
const corners = []; let cur = null;
for (let j = 0; j < N; j++) {
const i = (s0 + j) % N;
if (inC[i]) { if (!cur) cur = { start: i, end: i, apex: i, kmax: 0 }; cur.end = i; if (Math.abs(this.k[i]) > cur.kmax) { cur.kmax = Math.abs(this.k[i]); cur.apex = i; } }
else if (cur) { corners.push(cur); cur = null; }
}
if (cur) corners.push(cur);
// merge corners closer than 30 m with same direction
const merged = [];
for (const c of corners) {
const last = merged[merged.length - 1];
if (last && ((c.start - last.end + N) % N) * this.ds < 30 && Math.sign(this.k[c.apex]) === Math.sign(this.k[last.apex])) {
last.end = c.end; if (c.kmax > last.kmax) { last.kmax = c.kmax; last.apex = c.apex; }
} else merged.push(c);
}
for (const c of merged) {
let vmin = 1e9, imin = c.apex; let i = c.start;
for (let g = 0; g < N; g++) { if (this.vIdeal[i] < vmin) { vmin = this.vIdeal[i]; imin = i; } if (i === c.end) break; i = (i + 1) % N; }
c.vIdeal = vmin; c.minIdx = imin; c.dir = this.k[c.apex] > 0 ? 'L' : 'R';
c.radius = 1 / c.kmax;
// ideal braking point: walk back from start while ideal speed is falling
let b = c.minIdx; for (let g = 0; g < 200; g++) { const p = this.idx(b - 1); if (this.vIdeal[p] > this.vIdeal[b] + 0.05) b = p; else break; }
c.brakeIdx = b;
}
this.cornersRaw = merged;
}
_zones() {
const N = this.N;
// longest straight (low curvature run)
let best = { len: 0, s: 0 }, run = 0, rs = 0;
for (let j = 0; j < 2 * N; j++) {
const i = j % N; if (Math.abs(this.k[i]) < 1 / 600) { if (run === 0) rs = i; run++; if (run > best.len && run < N) best = { len: run, s: rs }; } else run = 0;
}
this.straight = best;
let sLen = best.len;
// start/finish line 35% down the main straight (real circuits: the real start line, first point of the outline)
this.startIdx = this.idx(best.s + Math.floor(sLen * 0.38));
if (this.def.start0) { let s0 = 0, bd = 1e18; const p0 = this.def.pts[0]; const sc = this._sc || 1; for (let i = 0; i < N; i++) { const c = this.c[i]; const d = (c[0] - p0[0] * sc) ** 2 + (c[1] - p0[1] * sc) ** 2; if (d < bd) { bd = d; s0 = i; } } let a = 0, b = 0; while (a > -N / 4 && Math.abs(this.k[this.idx(s0 + a - 1)]) < 1 / 300) a--; while (b < N / 4 && Math.abs(this.k[this.idx(s0 + b + 1)]) < 1 / 300) b++; if ((b - a) * this.ds > 260) best = { s: this.idx(s0 + a), len: b - a }; this.straight = best; sLen = best.len; this.startIdx = this.idx(s0); }
this.elevIdx = this.startIdx; // the height profile is measured from the first point of the real outline
if (this.def.startAt) { const sc = this._sc || 1, q = this.def.startAt; let bi = 0, bd = 1e18; for (let i = 0; i < N; i++) { const c = this.c[i], d = (c[0] - q[0] * sc) ** 2 + (c[1] - q[1] * sc) ** 2; if (d < bd) { bd = d; bi = i; } } this.startIdx = bi; } // the real start/finish line
this.pitBest = null; if (this.def.pitLen) this.pitBest = { s: this.idx(this.startIdx - Math.round(this.def.pitBack / this.ds)), len: Math.round(this.def.pitLen / this.ds) }; // the real pit lane extent (OpenStreetMap)
// re-index corners relative to the start line, number them T1..Tn
const rel = (i) => (i - this.startIdx + N) % N;
this.corners = this.cornersRaw.slice().sort((a, b) => rel(a.start) - rel(b.start));
this.corners.forEach((c, k) => { c.num = k + 1; });
// DRS zone: from 70 m after the straight start to 120 m before its end
this.drsStart = this.idx(best.s + Math.round(70 / this.ds));
this.drsEnd = this.idx(best.s + sLen - Math.round(120 / this.ds));
this.drsDetect = this.idx(this.drsStart - Math.round(250 / this.ds));
// sectors: thirds of the lap from the start line
this.sector2 = this.idx(this.startIdx + Math.round(N / 3));
this.sector3 = this.idx(this.startIdx + Math.round(2 * N / 3));
// pit lane on the right side of the main straight
this.pitSide = this.def.pitSide || -1;
if (this.pitBest) { this.pitFrom = this.pitBest.s; this.pitTo = this.idx(this.pitBest.s + this.pitBest.len); } else { this.pitFrom = this.idx(best.s + 10); this.pitTo = this.idx(best.s + sLen - 25); }
this.pitOff = this.pitSide * (this.hw + 9); this.pitHalf = 4.5;
this.pitBox = this.idx(this.startIdx - Math.round(60 / this.ds));
// grid slots behind the start line
this.grid = [];
for (let g = 0; g < 20; g++) {
const back = 12 + g * 8; const side = (g % 2 === 0 ? 1 : -1) * 3.2;
this.grid.push({ idx: this.idx(this.startIdx - Math.round(back / this.ds)), off: side });
}
}
// relative index distance from a to b going forward
fwd(a, b) { return (b - a + this.N) % this.N; }
// nearest centreline index searching around a hint
nearest(x, z, hint, range) {
const N = this.N; let bi = 0, bd = 1e18;
if (hint == null) { for (let i = 0; i < N; i++) { const c = this.c[i]; const d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < bd) { bd = d; bi = i; } } return bi; }
range = range || 40;
for (let j = -range; j <= range; j++) { const i = this.idx(hint + j); const c = this.c[i]; const d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < bd) { bd = d; bi = i; } }
return bi;
}
lateral(x, z, i) { const c = this.c[i], n = this.n[i]; return (x - c[0]) * n[0] + (z - c[1]) * n[1]; }
// checks used by the random generator
validity() {
const N = this.N; let minR = 1e9; for (let i = 0; i < N; i++) minR = Math.min(minR, 1 / Math.max(1e-6, Math.abs(this.k[i])));
let minSep = 1e9; const skip = Math.ceil(80 / this.ds);
for (let i = 0; i < N; i += 2) for (let j = i + skip; j < i + N - skip; j += 2) {
const a = this.c[i], b = this.c[j % N]; const d = Math.hypot(a[0] - b[0], a[1] - b[1]); if (d < minSep) minSep = d;
}
return { minR, minSep };
}
}

function randomTrackDef(seed) {
for (let attempt = 0; attempt < 60; attempt++) {
const r = mulberry32(seed * 97 + attempt * 7919 + 1);
const n = 9 + Math.floor(r() * 7); const pts = [];
const R = 380 + r() * 260;
for (let i = 0; i < n; i++) {
const a = (i / n) * Math.PI * 2 + (r() - 0.5) * (Math.PI * 2 / n) * 0.6;
let rad = R * (0.55 + r() * 0.5); if (r() < 0.22) rad *= 0.6;
pts.push([Math.cos(a) * rad * 1.25, Math.sin(a) * rad]);
}
// add a long straight: push two consecutive points outward and align
const def = { name: 'Generated Circuit #' + seed, width: 14, pts, smooth: 30 + Math.floor(r() * 30) };
try {
const td = new TrackData(def); const v = td.validity();
if (v.minR > 16 && v.minSep > 44 && td.length > 3200 && td.length < 7000 && td.straight.len * td.ds > 500) return td;
} catch (e) { }
}
return new TrackData(DEFAULT_TRACK);
}


// =====================================================================
//  CIRCUITS (layouts inspired by the real tracks, scaled to real lengths)
// =====================================================================
const CIRCUITS = [
DEFAULT_TRACK,
{ id: 'monaco', elevFix: [[0, 0], [0.068, -5], [0.112, -15], [0.131, -21], [0.164, -31], [0.231, -37], [0.262, -39], [0.36, -41], [0.45, -42], [0.55, -42], [0.63, -41], [0.7, -40], [0.74, -39], [0.795, -37], [0.84, -27], [0.9, -14], [0.96, -4]], startAt: [-327.5, 199.8], pitBack: 170, pitLen: 380, name: 'Monaco', country: 'Monaco', targetLen: 3337, width: 10, smooth: 8, street: 2.0, pts: [[150, 300], [230, 258], [300, 222], [338, 200], [352, 172], [400, 140], [480, 100], [540, 80], [590, 75], [630, 85], [646, 110], [650, 150], [630, 175], [602, 186], [586, 206], [602, 226], [640, 236], [660, 262], [664, 296], [640, 320], [560, 345], [470, 360], [432, 360], [410, 376], [385, 372], [332, 385], [300, 398], [270, 394], [250, 406], [225, 398], [200, 406], [162, 410], [136, 398], [128, 372], [138, 344], [146, 320]] },
{ id: 'montreal', pitBack: 260, pitLen: 658, pitSide: 1, name: 'Montreal', country: 'Canada', targetLen: 4361, width: 13, smooth: 14, street: 5, pts: [[1240, 150], [1400, 150], [1455, 158], [1485, 190], [1470, 232], [1430, 245], [1380, 262], [1345, 250], [1310, 268], [1200, 282], [1150, 292], [1115, 278], [1080, 296], [900, 300], [700, 292], [620, 300], [592, 286], [562, 302], [420, 305], [300, 302], [245, 290], [222, 252], [250, 215], [310, 205], [520, 188], [800, 168], [1100, 148], [1160, 142], [1185, 160], [1210, 150]] },
{ id: 'spa', pitBack: 348, pitLen: 550, name: 'Spa-Francorchamps', country: 'Belgium', targetLen: 7004, width: 14, smooth: 22, pts: [[220, 200], [150, 145], [110, 110], [98, 85], [118, 68], [150, 82], [200, 120], [270, 170], [330, 220], [365, 262], [385, 282], [405, 268], [440, 245], [600, 195], [820, 135], [862, 128], [880, 150], [902, 140], [925, 160], [945, 200], [932, 242], [895, 262], [840, 272], [780, 300], [745, 345], [748, 395], [785, 428], [825, 420], [860, 442], [915, 470], [948, 500], [930, 545], [860, 565], [720, 525], [580, 455], [450, 385], [345, 330], [300, 295], [282, 275], [268, 258], [245, 232]] },
{ id: 'monza', pitBack: 668, pitLen: 728, name: 'Monza', country: 'Italy', targetLen: 5793, width: 14, smooth: 18, pts: [[205, 700], [200, 450], [200, 260], [218, 225], [200, 205], [205, 180], [225, 120], [290, 60], [370, 38], [420, 42], [436, 62], [456, 52], [520, 68], [560, 105], [580, 155], [590, 195], [585, 240], [570, 350], [550, 450], [540, 520], [520, 545], [535, 570], [520, 605], [490, 700], [460, 790], [430, 850], [380, 875], [320, 870], [260, 840], [222, 790]] },
{ id: 'silverstone', name: 'Silverstone', country: 'Great Britain', targetLen: 5891, width: 15, smooth: 20, pts: [[700, 300], [700, 420], [690, 470], [695, 510], [670, 545], [640, 550], [610, 560], [600, 585], [620, 600], [600, 625], [480, 640], [380, 640], [330, 635], [310, 610], [300, 575], [320, 550], [345, 535], [340, 500], [330, 460], [330, 400], [350, 350], [380, 300], [370, 265], [395, 240], [380, 210], [405, 185], [480, 140], [580, 90], [620, 80], [650, 100], [655, 140], [680, 170], [700, 210], [702, 250]] },
{ id: 'interlagos', pitSide: 1, name: 'Interlagos', country: 'Brazil', targetLen: 4309, width: 13, smooth: 14, pts: [[400, 100], [250, 90], [200, 95], [180, 120], [190, 150], [175, 180], [200, 260], [240, 330], [270, 360], [310, 365], [360, 350], [400, 330], [418, 298], [405, 270], [378, 252], [345, 245], [312, 232], [300, 205], [318, 180], [345, 188], [368, 218], [400, 238], [432, 228], [452, 198], [462, 150], [442, 112]] },
{ id: 'redbullring', name: 'Red Bull Ring', country: 'Austria', targetLen: 4318, width: 14, smooth: 16, pts: [[120, 495], [300, 420], [330, 410], [345, 385], [420, 250], [470, 160], [490, 130], [475, 100], [445, 110], [360, 220], [280, 330], [255, 360], [230, 365], [190, 380], [165, 408], [125, 420], [92, 438], [74, 466], [80, 490]] },
{ id: 'bahrain', name: 'Bahrain', country: 'Bahrain', targetLen: 5412, width: 15, smooth: 16, pts: [[102, 670], [100, 350], [106, 308], [124, 284], [150, 273], [173, 288], [178, 326], [198, 348], [234, 340], [330, 270], [360, 270], [370, 300], [355, 340], [375, 380], [410, 385], [430, 360], [470, 300], [520, 250], [560, 260], [566, 300], [545, 324], [515, 338], [500, 385], [510, 450], [540, 500], [560, 540], [550, 580], [450, 650], [300, 700], [210, 735], [160, 735], [125, 718]] },
{ id: 'hungaroring', pitBack: 656, pitLen: 726, name: 'Hungaroring', country: 'Hungary', targetLen: 4381, width: 13, smooth: 12, pts: [[500, 100], [250, 100], [200, 110], [185, 140], [205, 165], [250, 175], [270, 200], [265, 240], [290, 280], [330, 290], [370, 300], [385, 330], [365, 355], [330, 370], [310, 390], [325, 410], [360, 430], [400, 425], [430, 400], [460, 410], [500, 390], [540, 360], [550, 320], [560, 260], [545, 220], [540, 170], [530, 120]] },
{ id: 'zandvoort', name: 'Zandvoort', country: 'Netherlands', targetLen: 4259, width: 12, smooth: 12, pts: [[600, 300], [800, 285], [850, 272], [872, 300], [848, 328], [790, 335], [735, 345], [712, 372], [735, 398], [790, 405], [830, 440], [820, 490], [770, 520], [700, 515], [640, 480], [600, 500], [560, 540], [500, 545], [460, 510], [470, 460], [520, 420], [530, 370], [500, 340], [530, 310]] },
{ id: 'melbourne', name: 'Albert Park', country: 'Australia', targetLen: 5278, width: 13, smooth: 14, street: 4, pts: [[200,700],[420,700],[470,690],[500,650],[520,600],[560,580],[620,560],[700,520],[760,470],[800,400],[830,320],[860,250],[880,180],[860,130],[810,120],[760,150],[720,190],[650,200],[600,170],[560,120],[500,100],[430,110],[380,150],[330,220],[280,300],[220,380],[160,450],[130,520],[140,600],[160,670]] },
{ id: 'shanghai', pitBack: 540, pitLen: 566, name: 'Shanghai', country: 'China', targetLen: 5451, width: 15, smooth: 14, pts: [[300,600],[560,600],[640,590],[700,560],[730,510],[710,470],[660,460],[630,490],[640,530],[600,540],[520,520],[440,490],[380,450],[360,400],[400,360],[480,340],[560,330],[620,300],[640,250],[600,210],[300,200],[150,190],[110,220],[120,260],[160,280],[200,320],[200,400],[180,470],[190,540],[230,590]] },
{ id: 'suzuka', pitBack: 676, pitLen: 854, name: 'Suzuka', country: 'Japan', targetLen: 5807, width: 13, smooth: 14, pts: [[200,500],[450,500],[520,490],[560,450],[540,400],[490,380],[460,340],[430,300],[390,280],[350,250],[330,200],[360,160],[420,150],[500,170],[580,200],[650,230],[720,230],[780,200],[840,170],[900,180],[930,230],[900,280],[820,300],[700,320],[640,350],[620,400],[650,450],[680,520],[640,580],[560,600],[400,600],[250,590],[180,560]] },
{ id: 'jeddah', pitBack: 418, pitLen: 912, pitSide: 1, name: 'Jeddah Corniche', country: 'Saudi Arabia', targetLen: 6174, width: 12, smooth: 10, street: 3, pts: [[300,900],[300,700],[290,660],[310,620],[290,580],[310,540],[300,480],[280,420],[300,360],[290,300],[300,220],[310,150],[340,100],[380,90],[400,130],[390,200],[400,280],[420,360],[410,440],[420,520],[430,600],[420,680],[430,760],[440,840],[430,900],[400,950],[350,960],[310,940]] },
{ id: 'miami', pitBack: 440, pitLen: 762, name: 'Miami', country: 'USA', targetLen: 5412, width: 14, smooth: 12, street: 4, pts: [[200,600],[500,600],[560,580],[580,540],[540,510],[500,480],[520,440],[600,420],[700,410],[760,380],[770,330],[730,300],[600,300],[450,300],[380,280],[360,240],[400,200],[600,190],[850,180],[900,210],[890,260],[850,300],[840,400],[830,520],[790,600],[700,640],[500,670],[250,670],[180,645]] },
{ id: 'barcelona', pitBack: 700, pitLen: 1006, name: 'Barcelona-Catalunya', country: 'Spain', targetLen: 4657, width: 14, smooth: 14, pts: [[300,600],[650,600],[700,580],[710,540],[680,510],[700,460],[760,420],[790,360],[770,300],[700,280],[620,300],[560,330],[500,310],[480,260],[440,230],[380,240],[340,280],[300,300],[230,290],[200,330],[220,380],[260,410],[250,460],[200,500],[190,560],[230,600]] },
{ id: 'madrid', name: 'Madring', country: 'Spain', targetLen: 5470, width: 13, smooth: 12, street: 3, pts: [[200,500],[550,500],[600,480],[620,440],[600,400],[560,380],[540,330],[580,280],[650,260],[720,280],[760,330],[800,380],[860,390],[900,350],[880,290],[820,240],[700,200],[500,180],[350,190],[260,220],[230,280],[260,330],[230,390],[180,430],[170,480]] },
{ id: 'baku', pitSide: 1, name: 'Baku City', country: 'Azerbaijan', targetLen: 6003, width: 12, smooth: 8, street: 2, pts: [[900,600],[900,420],[880,400],[780,400],[760,380],[760,300],[740,280],[600,280],[580,260],[580,200],[560,180],[480,180],[450,200],[420,170],[380,190],[350,160],[310,170],[290,210],[250,220],[200,260],[180,320],[150,380],[140,450],[160,520],[220,580],[350,620],[600,640],[850,640]] },
{ id: 'singapore', reverse: true, pitSide: 1, name: 'Marina Bay', country: 'Singapore', targetLen: 4940, width: 12, smooth: 8, street: 2, pts: [[300,600],[600,600],[640,580],[650,540],[700,520],[760,520],[800,490],[800,400],[780,370],[700,360],[680,330],[700,290],[760,280],[800,250],[800,180],[770,160],[600,160],[560,190],[520,200],[420,200],[390,230],[390,300],[360,330],[300,330],[270,360],[270,420],[240,450],[200,470],[200,560],[240,600]] },
{ id: 'cota', pitBack: 534, pitLen: 662, pitSide: 1, name: 'Circuit of the Americas', country: 'USA', targetLen: 5513, width: 15, smooth: 14, pts: [[500,610],[350,610],[200,610],[160,590],[150,550],[180,515],[230,485],[260,440],[300,405],[330,360],[380,325],[410,280],[460,245],[520,225],[565,245],[570,285],[620,305],[900,320],[945,350],[930,395],[870,405],[820,425],[780,465],[720,475],[690,505],[640,520],[610,555],[600,600],[570,615]] },
{ id: 'mexico', pitBack: 194, pitLen: 552, name: 'Hermanos Rodriguez', country: 'Mexico', targetLen: 4304, width: 15, smooth: 14, pts: [[150,300],[700,300],[740,320],[730,360],[690,380],[700,420],[760,440],[800,480],[790,530],[740,550],[600,550],[560,580],[500,600],[440,580],[400,560],[300,560],[220,540],[180,500],[200,460],[180,420],[140,400],[120,350]] },
{ id: 'lasvegas', pitBack: 332, pitLen: 506, pitSide: 1, name: 'Las Vegas Strip', country: 'USA', targetLen: 6201, width: 14, smooth: 10, street: 3, pts: [[300,800],[300,300],[310,260],[350,240],[400,250],[430,220],[470,200],[520,210],[540,250],[530,300],[560,330],[620,330],[650,360],[650,800],[640,860],[600,880],[540,870],[500,890],[440,900],[380,880],[340,860],[310,840]] },
{ id: 'lusail', name: 'Lusail', country: 'Qatar', targetLen: 5419, width: 15, smooth: 16, pts: [[200,600],[600,600],[660,580],[680,530],[650,480],[680,430],[740,400],[780,350],[760,290],[700,260],[640,280],[580,250],[520,200],[440,190],[380,220],[340,270],[280,290],[220,280],[170,320],[150,380],[170,440],[150,500],[160,560]] },
{ id: 'yasmarina', name: 'Yas Marina', country: 'Abu Dhabi', targetLen: 5281, width: 14, smooth: 12, pts: [[300,650],[150,650],[110,620],[120,580],[170,560],[220,520],[230,470],[200,420],[210,360],[260,330],[700,300],[900,280],[940,310],[920,350],[860,370],[760,380],[720,410],[740,450],[800,470],[820,520],[780,560],[700,570],[640,600],[580,640],[500,660],[400,660]] }
];
const REAL_TRACKS = {"melbourne":{"pts":[[-150.9,422.1],[-380.3,192.6],[-383,177.3],[-368.9,149],[-361.6,111.6],[-365.7,66.9],[-371.5,51.9],[-391.2,23.6],[-482.1,-63],[-549.3,-134.3],[-625.9,-231.8],[-702.7,-360.7],[-722.8,-403.8],[-717.5,-421.4],[-603.7,-446.6],[-587.6,-457.5],[-582.7,-472],[-581.7,-487.2],[-587.8,-666.1],[-572.4,-686.8],[-458.9,-768.6],[-436.6,-781.3],[-293.9,-837.3],[-231.6,-874.8],[-209.9,-877],[-155.9,-832.1],[-131.3,-822.9],[-46.1,-814.1],[5.3,-793.3],[49.7,-757.8],[67.6,-734.7],[84.3,-706],[99.6,-654],[126.8,-503.4],[127,-486.9],[124.4,-467.1],[110.2,-429.6],[70.2,-376.6],[63.3,-363.1],[48,-306.3],[23,-167.9],[23.5,-92.7],[27.6,-65.6],[44.3,-4.5],[68.7,45.3],[103.4,98],[131.1,127.3],[237.5,219.6],[261.1,231.7],[280.6,237.6],[379.1,237.9],[407.9,248.4],[574.6,386.7],[606.8,424.5],[621.7,448],[636.9,483],[692.1,664.5],[716.1,752],[723.4,796.1],[514.8,879.7],[496,882.9],[481.9,881.9],[467.3,875.9],[443.8,858.1],[380.3,744.1],[337.7,679],[325.1,676.9],[259.5,747.5],[242.2,761],[220.9,767.7],[186.3,760.3],[171,748.4]],"len":5278},"shanghai":{"pts":[[-86.7,369.4],[-179,392.4],[-216.1,393.9],[-246.5,383],[-262.9,372.6],[-283.7,350.1],[-296.1,321.9],[-296.1,289.7],[-289.9,264.1],[-272.4,243.8],[-249.9,234],[-229,234],[-212.8,240.1],[-201.5,255.3],[-212.8,315.2],[-199.3,335.5],[-182.9,341.7],[-165,338.1],[-143.6,311],[-134.5,281.4],[-133.4,263.6],[-136.2,248.5],[-151.5,221.5],[-170,199],[-219.5,146.4],[-257.8,96.9],[-328.7,18.7],[-346.7,-17.2],[-400.2,-171],[-412,-214.7],[-396.8,-226.2],[-379.4,-223],[-346.2,-198.6],[-309.6,-160.6],[-291,-133.5],[-200.4,21.3],[-170.6,53.1],[-132.2,70.4],[-112,74.4],[-88.4,74.4],[-47.3,63.1],[-27.1,50.5],[-7.9,34.9],[7.2,17.2],[48.9,-70.9],[59.6,-87.1],[70.8,-98],[105.7,-115.2],[142.3,-115.2],[171,-100.7],[189,-83.4],[230.7,-3.2],[240.8,7.8],[253.2,11.4],[275.7,5.1],[317.4,-49.6],[323,-60.5],[319.6,-80.3],[84.3,-469],[65.2,-469.5],[35.4,-437.2],[14,-427.3],[1.6,-429.4],[-10.7,-440.3],[-32.7,-469.5],[-39.5,-499.3],[-35.5,-531],[-30.4,-545.6],[-16.9,-563.3],[-4,-573.2],[33.2,-585.1],[66.9,-585.7],[106.9,-573.2],[123.2,-564.4],[145.7,-543.5],[642.6,207.9],[809.2,452.3],[814.3,463.2],[806.4,480.9],[770.3,468.4],[740.6,447.1],[575.7,223.5],[554.9,218.3]],"len":5451},"suzuka":{"pts":[[681.8,136.8],[957.6,472.3],[968.6,508.4],[968.3,525.2],[949.7,588.9],[941.8,602.2],[920.8,617.7],[903.5,621.9],[887.8,621.3],[870.5,615.6],[854.5,603],[754.5,451],[738.7,437.6],[704.5,429.7],[661.3,429.4],[639.6,423.2],[624.2,412.5],[612.6,398.5],[607.1,384.7],[587.7,311.4],[579.6,292.6],[566.6,276.4],[532.5,256.6],[513,253],[462.8,252.2],[439.6,247.8],[423.7,240.3],[407.3,227.7],[395.2,210.1],[387.8,192.2],[384.6,159.1],[412.4,78.4],[416.8,46.9],[407.6,18],[397.9,3.4],[379.4,-9.7],[330.1,-35.2],[288.9,-49.5],[236.3,-54],[214.3,-53.1],[195.9,-48.2],[133.4,-18.5],[105.4,4.3],[-13.5,144.8],[-28.2,148.2],[-171.5,159.1],[-184.5,142.4],[-206.6,50],[-240.4,-150.4],[-236,-181],[-198.7,-270.3],[-204.5,-283.7],[-219.7,-291],[-236.5,-284.5],[-318.2,-154.1],[-332,-138.1],[-357.7,-117.2],[-386.2,-100.3],[-408.9,-93.6],[-485.7,-86.3],[-513.8,-88.4],[-584.1,-105.9],[-651.2,-133.1],[-694.9,-162.3],[-717.1,-182.1],[-740.1,-207.3],[-755.2,-229.3],[-768.8,-253.4],[-802.5,-342.3],[-829.6,-396.8],[-842,-408.3],[-858.3,-415.6],[-877.7,-419.2],[-901,-418.7],[-943.7,-410.9],[-964.3,-402.5],[-981.1,-389.8],[-991.2,-373.7],[-995.1,-357.9],[-994,-338],[-989.4,-323.1],[-982.7,-308.2],[-948.7,-274.7],[-892.9,-227.4],[-817.9,-174],[-777,-148.6],[-690.3,-106.2],[-504.9,-37.7],[-162.3,78.9],[-143.9,79.4],[-105.6,70.6],[-71.5,57.6],[-13.8,25.8],[13.4,4.8],[134,-107],[188.7,-146.2],[227,-120.6],[244.9,-119.6],[255.1,-126.4],[290.9,-155],[312,-163.9],[361.8,-164.7],[387.2,-159.5],[434.1,-139.4],[461.2,-121.2],[485.5,-98.8]],"len":5807},"bahrain":{"pts":[[-358.1,50.3],[-348.7,-284.8],[-339.8,-504.2],[-326.8,-515.6],[-264.6,-461.9],[-252.2,-457.3],[-238.6,-458.3],[-159.3,-483.8],[-123.1,-484.8],[397.3,-384.8],[415.1,-379.6],[424.6,-369.8],[426.9,-357.2],[419.2,-331.7],[395,-307.2],[314.5,-247.3],[251.6,-183.2],[211.4,-104.5],[187.7,-90.4],[168.8,-88.3],[111.9,-97.7],[80.6,-94.1],[67.5,-87.3],[51.6,-72.7],[-63.9,72.6],[-75.1,82.6],[-91.1,85.1],[-101.1,77.4],[-104.7,61.7],[-104.1,37.8],[-60.3,-230],[-57.9,-250.4],[-60.9,-269.2],[-73.3,-297.2],[-120.8,-337.9],[-134.4,-339],[-153.5,-220.4],[-168.7,33.1],[-180.6,337.9],[-178.2,361.8],[-168.7,375.9],[-153.9,383.7],[-133.2,387.9],[-111.9,386.3],[-85.2,381.1],[-57.9,368.1],[-34.9,352],[-12.4,329.1],[1.3,306.6],[26.7,241],[40.9,213.3],[54.5,197.2],[72.3,182.6],[93.6,169.6],[123.2,162.3],[155.7,161.7],[178.8,167],[290.8,221.6],[321.6,247.7],[337.5,275.4],[337.5,288.4],[330.4,301.9],[296.7,330.1],[-317.9,671.9],[-329.1,677.6],[-346.9,678.2],[-381.8,613.5],[-384.2,590.6],[-375.9,310.3]],"len":5412},"jeddah":{"pts":[[241.4,866.1],[100.6,457.3],[85.6,449.5],[53.4,459.9],[37,453.9],[27.7,434.5],[33.3,402.9],[57,329.4],[60,297.5],[19.2,55.8],[16.5,18.6],[9.9,6.3],[-22.8,-6.5],[-50.4,-26.5],[-66.8,-52.5],[-75.6,-78.5],[-77.1,-110.1],[-72.6,-134.6],[-34.9,-201.5],[-31.1,-220.8],[-33.5,-250.4],[-45.2,-300.2],[-59.4,-322.3],[-108.9,-361.8],[-114.9,-384.4],[-113.2,-480.3],[-109.9,-501.2],[-89.1,-527.7],[-72.6,-539.1],[-22.6,-558.8],[-9.2,-580.2],[4.7,-656.4],[30.9,-734.3],[41.6,-817.3],[35.1,-1003.7],[23.7,-1195.8],[19.3,-1208.2],[8.1,-1223.8],[-6.2,-1233.5],[-28.1,-1241.1],[-50.2,-1237.7],[-79.6,-1220.1],[-92,-1197],[-98.1,-1165.3],[-96.6,-1136.8],[-90.9,-1113.8],[-40.2,-1029.3],[-25.5,-989.9],[-15.7,-930.2],[-16.8,-903.2],[-20.1,-871.8],[-31.1,-838.9],[-75.4,-745.2],[-81.6,-710],[-81.2,-667.3],[-98.1,-641.2],[-114,-632.3],[-131.2,-627.2],[-148.4,-622.2],[-172.6,-601.9],[-183.8,-583.5],[-193.6,-536.9],[-195,-501.4],[-188.4,-421.6],[-176.4,-385.7],[-124.3,-268.7],[-113.4,-225.6],[-108.6,-187.1],[-111.9,-78.8],[-105.9,-42.7],[-92.7,-2.6],[-80.8,22.7],[-20.7,122.8],[-7.3,156.3],[6.7,206.8],[13.3,286.2],[12.1,324.7],[-0.6,406.5],[-10.3,437.5],[-9.3,450.9],[-5.5,464.5],[4.8,479.4],[42,510.5],[55,526.3],[67,548.1],[84.5,628.1],[84.7,648.8],[76.8,672.6],[3.9,812.9],[-9.7,846.4],[-20.6,885.2],[-24.6,912.6],[-26.3,937.4],[-21.4,994.1],[24.9,1158.9],[44.1,1202.5],[72.4,1254],[117.4,1314.7],[152.4,1354.8],[197.9,1394.9],[329.7,1485.3],[354.3,1495.5],[370.7,1491],[385.1,1481.9],[394.2,1466.2],[393.3,1449.6],[325.1,1132.1],[301.9,1050]],"len":6175},"miami":{"pts":[[37.7,-160.9],[243,-33.6],[238.9,-3.8],[195.2,28.4],[181.6,43],[177.1,69.3],[181.6,97.2],[177.3,131.6],[166.8,153.6],[127.1,185.1],[82,200.5],[52.7,207.1],[9.4,208.1],[-24.5,202],[-64.2,184.3],[-294.7,46.9],[-326.6,43],[-343.6,45.2],[-365.2,52],[-383.4,62.1],[-421.4,89.9],[-446.9,94.1],[-469.8,92],[-494.4,80.2],[-538.6,38.9],[-562.2,27.3],[-586.5,22.5],[-642.7,35.9],[-665.4,46.6],[-682.1,61.9],[-698,86.7],[-704.2,113],[-703.5,135],[-698.6,149.8],[-690.5,160],[-674,168.9],[-654.1,168.9],[-629.4,163.5],[-601.9,163.6],[-441.3,196.4],[-169.9,186.6],[37.3,255.7],[100.3,266.2],[163.7,267],[230.2,256.1],[494.3,160.2],[549.2,137],[648.5,84.6],[702,50.6],[712.7,36.3],[709.2,24.3],[699.5,15.1],[657.8,-12.4],[648.5,-30.9],[646.5,-50.3],[652,-73.8],[665.2,-87],[680.7,-93.2],[726.7,-90.4],[749.6,-93.5],[775.1,-114.9],[799,-157.4],[775.3,-179.1],[774.9,-194.9],[793.9,-255.8],[783.8,-273.1],[736,-277.4],[45.1,-301.8],[-505.8,-326.5],[-521.9,-322.3],[-525.3,-309.7],[-519.8,-294],[-471,-254.8],[-439.1,-237.8],[-413,-231.2],[-390.1,-233.1],[-296.7,-273.7],[-260.1,-283.4],[-215.1,-287.3],[-170.6,-281.1],[-128.7,-263.7]],"len":5412},"montreal":{"pts":[[247.8,284],[288.9,473.1],[298.7,532.4],[300,581.4],[284.8,712.7],[287.6,728.4],[298.2,738.3],[337.4,755.5],[349,772.7],[342,795.6],[331.4,804.5],[318,809.7],[281.1,805.5],[203.5,782],[144.9,747.1],[78.8,690.9],[39.6,654.4],[32.1,643],[30.8,624.2],[40,590.4],[34,571],[-41.3,479.8],[-95.3,438.2],[-111.9,416.3],[-121.2,392.8],[-129.9,349.6],[-129.4,195.4],[-143.8,178.7],[-159.9,175.1],[-194.1,181.8],[-209.3,177.6],[-222.3,169.3],[-239.8,149.5],[-251.8,119.8],[-264.7,65.1],[-274.5,-69.3],[-272.1,-175.7],[-262.5,-268.9],[-256.9,-301.2],[-218.1,-456.4],[-211.7,-470.6],[-167.3,-483.1],[-145.1,-501.3],[-128.5,-534.6],[-90.2,-689.3],[-75,-773.2],[-69.9,-832.2],[-68,-912.4],[-99.5,-1079.1],[-92.1,-1093.7],[-79.6,-1095.8],[-66.2,-1087],[-54.6,-988.5],[-10.3,-893.6],[91.3,-630],[231.6,37.5],[224.3,53.1],[206.8,64.1],[204.4,81.8]],"len":4361},"monaco":{"pts":[[152,-248.3],[152.6,-267.2],[163.9,-288.1],[273.6,-434.8],[293.4,-434.3],[306.4,-418.3],[308.7,-390.9],[337.3,-342.4],[356.4,-343.1],[324.5,-389.4],[321.2,-402.9],[383.2,-433.7],[397.1,-434.7],[407.1,-419.8],[404.5,-353.9],[394.3,-286.1],[383.7,-243],[371.9,-212.3],[351.6,-177.1],[294.5,-110.8],[246.2,-81.4],[161.9,-41.6],[124.6,-28.8],[15.2,-6.8],[8.2,14.3],[-11,19],[-23.5,11.9],[-245.2,41.8],[-260.7,66.6],[-275.2,102.6],[-281,137.8],[-281.2,166.5],[-278,192.1],[-251.5,215.1],[-227.6,335.2],[-247.4,355.6],[-238.7,399.1],[-221.9,434.7],[-207.5,455.3],[-189.3,473.5],[-149.7,495.6],[-145.4,508.5],[-154.2,519.4],[-200.9,529.9],[-221.8,528.7],[-231.7,520.1],[-236.3,494.8],[-275.2,439.6],[-285.4,411.5],[-314.2,308.1],[-328.6,190.6],[-324.3,105.2],[-311,60],[-310.5,29],[-300.8,20.7],[-283.7,16.6],[-192.9,5.3],[-90.8,-23.8],[-34.3,-31.1],[58.3,-71.2],[145.7,-86.9],[160.6,-92.1],[178.7,-103.4],[194.4,-119.7],[203.2,-133.4],[207.2,-147.7],[206.5,-162.8],[203.9,-176.9],[190.8,-207.3],[157.3,-236.7]],"len":3337},"barcelona":{"pts":[[320.5,-113.4],[-44.7,464.8],[-66.6,483.2],[-95.9,482],[-137.3,458],[-163.7,454.8],[-180.7,458.4],[-261.9,517.5],[-296,530.9],[-320.5,532.9],[-346.7,530.5],[-376.3,518.2],[-399.2,499.3],[-417.5,475.4],[-433,436.4],[-436.3,404.7],[-433.2,367.1],[-416.9,311.6],[-407.8,292.2],[-273.5,80.3],[-255.6,67.2],[-236.2,62.5],[-213.9,66.9],[-202.4,73.3],[-181.1,93.1],[-171.1,113],[-166.5,151.3],[-170.8,181],[-190.1,220.1],[-280.4,360.4],[-283.1,378.2],[-272.1,400.7],[-249,410],[-232.4,405.7],[-96.5,344.7],[-59,318.8],[-40.1,301.1],[-26.8,285.1],[27.2,200.9],[35.6,179.5],[33.3,165.7],[26.4,153.3],[-22.3,118.2],[-41.1,92.1],[-113.7,-79],[-116.8,-110.5],[-112.7,-134.6],[-105.1,-148.3],[-86.8,-171.2],[-74.4,-180.8],[357.9,-401],[373,-409.5],[384.8,-426],[382.7,-446.6],[359.6,-470.3],[331.7,-480.4],[304.3,-482.9],[277.7,-478.6],[258.3,-469.4],[208.3,-432.5],[195.6,-426.9],[176.1,-425.5],[139.3,-444.4],[126.8,-467.4],[124.6,-487],[128.4,-504.7],[135.2,-517.3],[259.1,-620.3],[283.6,-632],[315.8,-634.9],[342.5,-626.9],[483.8,-537],[503.9,-520.2],[516.8,-499.8],[524.2,-471.6],[521.5,-434.4],[507.3,-406.5]],"len":4655},"redbullring":{"pts":[[232.5,370.3],[-67.7,450.8],[-82.4,452],[-92.3,443.1],[-108.8,411.3],[-218.1,260.7],[-262.7,189.9],[-303.5,120],[-388.5,-62.8],[-416.7,-108.2],[-460.1,-160.9],[-598.9,-298.9],[-602.4,-317.2],[-577.3,-324.9],[-522.7,-331.2],[-411.8,-332.8],[-295.9,-317.6],[-105.7,-281.1],[-18.9,-269.8],[168.6,-261.9],[183.8,-256.7],[193.2,-246.3],[196.8,-234.8],[195.9,-222.8],[181.6,-198.1],[157.4,-167.1],[130.1,-143.1],[100.1,-126.9],[63.9,-115],[24.5,-108.7],[-16.7,-111.4],[-176.4,-136.9],[-197.9,-134.2],[-215.3,-128.1],[-244,-103.5],[-252.5,-86.8],[-257.8,-51.9],[-250.3,-20.2],[-172.9,114.3],[-159.8,128.4],[-139.3,141.3],[-115.5,146.6],[-92.7,144.5],[-68.6,134.6],[-53.8,122.7],[-9,70],[30.7,44.9],[60.8,34],[92.1,27.3],[530.6,17.4],[550.7,17.9],[570.4,24.7],[586.6,36.7],[599.5,52.8],[609.3,74.1],[648.3,204.5],[650.5,216.4],[643.8,232.1],[608.5,256],[553,281.5]],"len":4318},"silverstone":{"pts":[[68.5,-770],[255.2,-786.1],[288.4,-784.2],[314,-775.8],[330.6,-764.8],[350.4,-741.9],[362.9,-715.8],[401.9,-572.6],[410.4,-512.1],[424.1,-272.5],[467.5,-180.7],[463,-143.2],[431.4,-60.3],[429.4,-27],[434.2,-3.1],[476.8,60.5],[484.1,80.4],[484.9,103.8],[479.6,125.1],[460.6,148.6],[377.2,200.2],[358.9,217.9],[69.3,745.2],[-26.3,888.5],[-43.2,903.6],[-63.1,913.5],[-83.7,918.7],[-123.8,912.4],[-141.6,904.7],[-157.4,892.2],[-170.8,872.3],[-195.1,820.8],[-217.8,781.6],[-258.7,729.6],[-310.2,675.9],[-383.4,588.9],[-400.9,583.1],[-441.7,615.5],[-471.7,614.4],[-497.6,588.9],[-514.3,567],[-526.4,543.5],[-542.2,492.5],[-541,470.6],[-520.4,437.2],[-246.5,83.5],[-236.1,71.4],[-217.8,59.5],[-196,54.3],[-178.1,53.7],[-38.4,69.9],[12.7,60],[34.5,48],[177.1,-64.5],[197.8,-76.5],[218.4,-74.4],[231.4,-58.8],[255.7,25.7],[263,37.6],[273,44.9],[297.8,39.7],[305.9,29.3],[335.4,-55.7],[340.7,-101.6],[339.1,-126],[-140.5,-569.9],[-170.4,-586.6],[-191.8,-589.7],[-214.2,-587.2],[-236.8,-576.2],[-244.9,-566.3],[-250.6,-551.7],[-259.9,-475.6],[-265.2,-460.1],[-276.5,-447.5],[-293.5,-439.2],[-312.1,-436.5],[-332.8,-441.8],[-347.4,-451.7],[-363.2,-476.6],[-364.4,-491.2],[-361.5,-506.9],[-290.7,-649.6],[-253,-690.9],[-204.4,-728.9],[-153,-748.1]],"len":5891},"spa":{"pts":[[-257.2,-1053.8],[-370.7,-1250.8],[-366.9,-1267.4],[-344.7,-1267.9],[-216.6,-1206],[-173,-1179.3],[-87,-1112.1],[118.7,-871.9],[130.9,-860.4],[189.2,-823.5],[205.5,-807.4],[228.2,-765.6],[242.1,-687.4],[247.1,-674],[396.9,-433.8],[412,-401.5],[421.7,-377.5],[606.4,258.2],[630.7,344.8],[632,358.8],[629.4,374.4],[621,386.9],[584.1,414.5],[572.8,440.6],[573.6,456.2],[594.6,549.5],[590.8,580.2],[579.5,596.4],[326.9,771.5],[311.8,777.8],[296.6,778.2],[280.7,773.6],[267.6,764.2],[258.4,750.7],[253.8,722.5],[258.4,708.9],[266.8,694.9],[279,685],[383.5,620.9],[394.9,609.4],[401.1,597.9],[403.6,584.4],[402.4,567.7],[359.1,441.6],[333.5,326.5],[296.6,124.4],[279,94.1],[263.9,79.5],[228.7,61.2],[146.8,53.9],[122.9,56.6],[78.8,72.2],[60.7,84.2],[39.8,103.5],[26.4,122.7],[11.7,150.3],[-100.4,428.1],[-111.8,448.5],[-125.2,462.5],[-143.6,472.9],[-162.1,478.1],[-179.3,478.6],[-196.5,475],[-251.5,445.8],[-270.8,442.7],[-307.8,450.5],[-322.9,461],[-344.3,489],[-441.2,640.1],[-462.6,655.3],[-476.9,658.4],[-492.8,657.4],[-506.6,651.1],[-610.7,575.6],[-630.4,547.9],[-640.5,516.1],[-638.5,477.1],[-609.9,399.9],[-587.3,359.8],[-562.4,324.9],[-524.7,282.8],[-461.8,221.7],[-424.8,193.1],[-231.3,91],[-207.8,76.4],[-165,39.9],[-131.1,-2.9],[-109.2,-42.9],[-44.2,-189.9],[-39.9,-210.7],[-39.2,-236.8],[-43.3,-260.2],[-124.7,-472.3],[-140.3,-540.5],[-147.9,-604.1],[-157.1,-739.1],[-149.9,-754.2],[-127.3,-754.2],[-102.5,-756.3],[-94.1,-771.9]],"len":7004},"hungaroring":{"pts":[[-370.3,273],[-629.2,68.4],[-637.7,50.7],[-632.8,33],[-619.5,24.2],[-546.1,23.6],[-515.5,28.8],[-458.1,48.6],[-419.1,72.6],[-255.9,200.8],[-232.4,209.6],[-201.2,202.8],[-182.2,182.6],[-177.3,152.8],[-183.9,133],[-230.6,54.3],[-236.4,28.3],[-230.1,5.9],[-82.6,-291.6],[-66.1,-320.8],[-23,-374],[-14.6,-389.6],[-58.1,-564.7],[-57.7,-588.1],[-49.7,-610.6],[-19.1,-632.9],[5.9,-634.5],[35.2,-624.6],[97.4,-580.8],[202.7,-468.3],[207.6,-445.3],[188.1,-421.4],[199,-370.6],[221.8,-285.3],[228.5,-269.8],[238.3,-257.8],[253,-250],[332.5,-237.5],[354.3,-226.5],[367.6,-210.8],[372.5,-180.1],[354.3,-55.6],[355.2,-23.3],[363.7,2.3],[426.7,102.3],[433,117.3],[434.8,137.7],[431.2,158.6],[419.6,177.3],[214.8,409.2],[181.9,445.7],[159.2,450.3],[146.7,441],[70.3,356.6],[20.1,315.9],[2.3,307.6],[-30.2,312.8],[-46.2,337.8],[-45.7,358.7],[-35.5,376.3],[81.9,472.2],[91.2,493.6],[91.6,521.7],[81.9,544.1],[73.4,553.5],[45.4,568.1],[29.9,570.2],[13.4,568.1],[-15,553]],"len":4381},"zandvoort":{"pts":[[-340.5,-79.7],[-190,-437.5],[-180.6,-448.1],[-167.9,-454.1],[-154.1,-455.9],[-141.2,-453.2],[-129.1,-445.1],[-120.7,-434.8],[-116.2,-421.9],[-115.9,-407.7],[-162.5,-296.4],[-173.6,-257.5],[-178.1,-216.9],[-175.7,-178.9],[-179.3,-163.4],[-204.8,-139.3],[-273.6,-112.5],[-286.6,-102.8],[-290.6,-75.5],[-285.3,-62.4],[-275.6,-53],[-263.3,-48],[-244.6,-48.4],[-152.1,-77.7],[-109.2,-85.7],[-72.1,-86.9],[-39.4,-84.5],[49.8,-64.9],[83.2,-62],[135.3,-74.3],[169.5,-91.4],[209.7,-117.5],[237,-130.3],[261.2,-137.3],[318.4,-140.3],[423.6,-133.9],[447.8,-128.4],[470.3,-117.2],[486.3,-103.6],[506.5,-72.5],[511.8,-53.4],[511.6,-13.4],[505.8,6.7],[493.1,28.6],[444.8,94.1],[427,123.1],[386.7,209.7],[359.3,217.3],[320.5,218.1],[293.5,213.5],[265.5,204],[235.6,189.8],[205.9,168.8],[187.5,148.5],[184.2,136.2],[187.1,123.1],[198.5,106.8],[214.8,96.4],[238.8,87.6],[319.3,71.4],[355.3,57.7],[375.2,43.8],[382.7,27.1],[383.7,8.8],[377.3,-9.3],[360.6,-25.8],[345.7,-31],[268,-40.4],[189.8,-40.1],[106.7,-30.2],[36.5,-12.6],[-55,18.7],[-100.8,38],[-151.9,65.9],[-180.6,33],[-194.1,24.7],[-211.3,24.1],[-228.2,31.9],[-237.2,44],[-241.3,56.9],[-199.5,301.4],[-198.7,316],[-202.9,330.9],[-216,351.6],[-231.9,362.3],[-249,366.2],[-336,366.6],[-379.7,356.1],[-398,347.9],[-422.3,328.8],[-448.9,289.8],[-456.8,265.5],[-459.3,244.2],[-457.1,209.3],[-450.4,184.6]],"len":4259},"monza":{"pts":[[-414.3,487.5],[-361.2,-117.6],[-354.3,-129.1],[-325.8,-129.1],[-316.5,-142.6],[-342.4,-245.3],[-346.1,-271.8],[-347.5,-295.8],[-335.9,-449],[-327.6,-489.1],[-300.9,-554.2],[-285.2,-578.8],[-247.4,-622],[-197.7,-661],[-169.6,-677.2],[-137.8,-692.9],[-70.9,-713.6],[-31.3,-720.5],[167.3,-737.6],[372.4,-750.1],[383.4,-758.5],[389.8,-781],[397.2,-791.3],[459.9,-804.8],[681.5,-878.3],[697.2,-882],[726.2,-879.3],[755.3,-863.2],[773.3,-840.9],[777.8,-828.8],[802.8,-584],[800,-562.5],[779.2,-542.7],[557,-421.5],[475.5,-376],[419.3,-335.4],[-33.2,59.6],[-51.1,80.9],[-47.9,150.2],[-53,171.6],[-67.7,199.8],[-111.9,242],[-120.7,268.5],[-140.5,431.1],[-222.1,1210.5],[-231.8,1236.1],[-240.6,1246.6],[-264.9,1265.3],[-298.6,1274.2],[-328.1,1270],[-360.8,1256.4],[-387.1,1237.2],[-414.3,1204.3],[-432.2,1167.9],[-446,1123.5],[-452,1075.1],[-454.3,863.5]],"len":5793},"madrid":{"pts":[[384.9,838.2],[197.7,870.9],[186.5,877.6],[184.8,920],[113.8,937.6],[83,935.9],[44.7,920],[17.5,894.2],[-203.9,545.3],[-227.3,497.8],[-248.3,445.7],[-264.4,385.2],[-271.8,320.2],[-269.3,271.2],[-262.5,218.5],[-244,168.8],[-218.1,127.8],[-237.2,104.6],[-224.3,71.5],[-226.7,47],[-239.7,2.3],[-250.8,-28.4],[-280.4,-71.8],[-306.9,-170.5],[-317.4,-199.3],[-330.4,-213.3],[-300.1,-246.7],[-289.6,-263.9],[-289.6,-281.1],[-296.4,-301.8],[-327.3,-358.2],[-329.8,-373.8],[-331,-480.4],[-327.9,-522],[-315.5,-539.5],[-258.2,-584.8],[-246.4,-608.1],[-247.1,-636.3],[-250.8,-653.1],[-287.8,-741.9],[-291.5,-771.3],[-289,-801.4],[-276.1,-828.3],[-256.3,-851.6],[-226.7,-866.3],[-194.6,-871.1],[-160.1,-869.3],[-126.2,-852.2],[-93.5,-823.4],[-73.8,-790.3],[-68.2,-751.7],[-70.6,-716.8],[-84.2,-680.1],[-96.4,-658.9],[-115.1,-627.7],[-216.9,-501.6],[-267.4,-424.3],[-271.8,-410.8],[-268,-391.9],[-246.4,-371.7],[-173.7,-321.2],[-144.1,-295.4],[-131.1,-274],[-124.9,-252],[-124.9,-142.5],[-121.3,-121.1],[-109.5,-96],[-92.2,-70],[-73.8,-49.8],[-48.4,-34.4],[-18.8,-24.7],[117.5,-24.7],[165,-48.6],[176.7,-51.7],[187.2,-42.4],[224.2,12.6],[291.5,130.6],[313.1,144.1],[334,147.7],[414.2,137.3],[452.4,138],[491.3,151.4],[517.2,176.8],[529.6,200.1],[578.3,477],[583.9,491.7],[599.9,493.6],[623.3,476.4],[637.5,472.7],[732.5,461.1],[741.1,470.3],[779.4,613.3],[797.9,721.1],[799.7,749.3],[784.3,767.1]],"len":5474},"baku":{"pts":[[1047.1,-409.6],[1197.7,-473.7],[1211.8,-498.3],[1209.2,-511.2],[1084.2,-785.9],[1068.2,-792.1],[747.9,-667],[282.3,-455.4],[278.7,-433.7],[355.8,-246.8],[355,-234.4],[198.4,-166.4],[87.7,-99],[70.4,-77.9],[70.8,-55.5],[81.2,-28.9],[77.7,-16.5],[64.3,-3.4],[-218.9,210.9],[-231.3,211.3],[-241.6,198.9],[-301.6,28.4],[-323.2,29.5],[-353.6,13.8],[-394.1,13.2],[-414.8,-37],[-424.8,-51.3],[-439.4,-49.9],[-499.2,-28.6],[-642.3,34.9],[-672.1,48.8],[-759.5,101.1],[-781.2,117.5],[-794.1,142.5],[-844.7,316.4],[-835.4,550.4],[-629.6,665.3],[-528.2,712],[-514.1,708.8],[-413,529],[-246.5,378.1],[-234,349],[-212.7,228.5],[-201.1,211.7],[58.8,14.7],[145.9,-27.6]],"len":6003},"singapore":{"pts":[[682.7,-115.4],[714,128.7],[711.2,142.5],[661.9,216.8],[646.7,221],[538,215.1],[400.2,200.5],[382.7,196],[363,180],[355.8,161.2],[355.4,131.5],[-75.1,103.1],[-109.7,99],[-134,92.5],[-158.9,80.3],[-311,-50.8],[-334.3,-50.2],[-350.3,-37.6],[-368.7,17.9],[-452.6,438.4],[-474.2,455.2],[-489,453.1],[-512.4,421.9],[-521.1,403.2],[-574.5,359],[-610.1,325.8],[-618.5,313.9],[-627.1,285.1],[-623.4,261.3],[-617.4,249.4],[-652.2,231.1],[-708,190.3],[-714,178.1],[-717.5,145.7],[-692.5,102.8],[-529,-189.1],[-508.4,-207.4],[-488.3,-211.4],[-448.3,-185],[-356.2,-89.2],[-341.2,-86.7],[-298.6,-169.1],[-250.1,-250.7],[-241.2,-263.9],[50,-106.6],[92.2,-90.5],[121.4,-85.1],[485.6,-63.8],[499.7,-66.5],[518.1,-75.1],[533.2,-85.7],[542.9,-103.2],[545.3,-119.9],[542.6,-159.6],[532.1,-213.6],[486.1,-334.6],[483,-353.4],[488.4,-431.1],[497.6,-452.2],[510.3,-464.9],[530.7,-463.4],[552.7,-436],[562.7,-427.6],[585.7,-416.3],[605.1,-411],[629.4,-413.3],[641.8,-408.3],[651.9,-385.3],[661.6,-266.4]],"len":4928},"cota":{"pts":[[-469.6,379],[-304.4,509.7],[-223.5,562.3],[-205.3,570.1],[-191,560.8],[-244.6,385.7],[-244.6,358.6],[-236.7,327.9],[-220.1,300.2],[-208.2,286.7],[-41.7,182.4],[-19.6,155.9],[-0.1,105.9],[15.3,85.6],[76.2,55.8],[86.4,48],[98.5,29.8],[105.9,-17.7],[113.9,-43.6],[127,-64.5],[146.9,-84.3],[191.3,-109.3],[225.6,-112.5],[240.4,-108.3],[344.1,-61.4],[380,-76],[402.1,-93.7],[446,-145.2],[468.8,-158.8],[491.1,-160.9],[517.3,-150.5],[531.5,-135.4],[541.2,-118.7],[556.1,-108.3],[734.4,-145.8],[752.1,-153.1],[978.2,-426.1],[993.1,-457.4],[982.3,-469.9],[961.8,-468.9],[779.4,-411],[652.3,-375.6],[464.3,-332.2],[239.8,-291.1],[142.9,-277.1],[-142.6,-245.8],[-178.5,-237.5],[-156.8,-201.6],[-91.9,-113],[-63.4,-67.1],[-63.4,-50.5],[-81.1,-36.9],[-93,-35.4],[-146,-39.6],[-160.2,-51.5],[-179.7,-99.5],[-187.1,-109.9],[-226.9,-149.4],[-273.6,-156.2],[-290.2,-142.1],[-195.1,28.2],[-193.3,55.3],[-205.9,97.5],[-223,128.8],[-234.3,137.1],[-301.5,167.8],[-323.2,171],[-362,166.8],[-400.1,153.2],[-429.8,134],[-499.9,34],[-548.3,-26.5],[-571.7,-37.9],[-618.4,-25],[-818.4,62.1],[-829.8,69.9],[-836.6,85],[-824.1,101.2]],"len":5514},"mexico":{"pts":[[-480.3,-384],[-5.7,-319.5],[116.7,-308.5],[328,-279.9],[593.3,-240.8],[648,-229.8],[662.3,-222],[665.4,-209],[656.7,-138.1],[695.9,-113.6],[694.6,-59.9],[685.9,-23.4],[656.7,43.8],[534.9,249],[379.5,492.3],[384.6,515.3],[432.4,546.1],[429.9,558.6],[415.7,570.4],[332.9,630],[319.9,628.9],[305,619.5],[302.5,600.8],[339.2,303.2],[329.9,288.1],[277.7,255.2],[252.8,231.8],[233.5,188],[212.4,161.5],[183.2,146.4],[48.9,126],[34,121.4],[20.3,108.3],[-0.8,47.4],[-15,27.1],[-136.2,-39.1],[-164.9,-51.1],[-206.5,-61],[-546.4,-111.5],[-553.3,-122.5],[-566.3,-275.1],[-573.7,-286.6],[-589.3,-288.7],[-610.5,-262.6],[-625.4,-254.3],[-669.5,-268.9],[-726,-275.1],[-739.7,-281.9],[-744,-295.5],[-740.4,-311.6],[-721.7,-350.7],[-706.1,-372.1],[-688.1,-386.7],[-665.1,-398.2],[-644,-403.8],[-623.5,-404.4]],"len":4304},"interlagos":{"pts":[[-189.9,308.5],[-125,557.9],[-104.7,592.4],[-87.1,602.4],[-65.5,600.2],[-41.2,580.3],[-23.4,560.6],[-7.1,552.2],[15.6,556],[44.1,573.4],[66.8,582.6],[99,588.9],[113,589.7],[149.5,583.9],[187.2,566.4],[219.9,537.1],[239.9,505.6],[247.1,488.5],[275,396.8],[408.6,-121.9],[398.3,-150.2],[374.1,-163.4],[276.8,-180.8],[230.7,-172.8],[203.4,-156.9],[177.4,-132],[-29.1,145.1],[-53,156.2],[-68.5,158.2],[-91.8,157.6],[-119.6,151.2],[-149.4,136.1],[-158.8,127.8],[-171.1,107.8],[-175.6,91.7],[-192.4,6.6],[-193.3,-26.5],[-189.3,-39.3],[-178.4,-48],[-165.1,-50.8],[-148.6,-45.5],[-116.6,-22.8],[-94.8,-17.7],[-76.5,-22.6],[-63.9,-32.8],[-53.1,-54.6],[-54,-75.6],[-68.1,-98.7],[-108.3,-138],[-135.5,-172.7],[-143.5,-194.6],[-152.6,-238.2],[-153.1,-265.2],[-144.3,-278.5],[-132.6,-281.9],[-117.8,-277.6],[-46.6,-198.1],[-28.6,-185],[-7.9,-177.2],[14.4,-174.1],[46.1,-176.8],[76.5,-190.5],[92.4,-203.3],[101.3,-214.9],[195.9,-365.2],[198.4,-378.3],[192.8,-392.8],[169.2,-407.9],[86.4,-437.5],[74.2,-439.4],[49.5,-436.8],[-19.4,-423.1],[-81.7,-398.1],[-132.9,-368.6],[-158,-345.9],[-177.5,-319.7],[-192.6,-282.4],[-214.7,-193.8],[-222.3,-147.3],[-251.3,-34.4],[-254.2,9.9],[-249.4,62.9]],"len":4309},"lasvegas":{"pts":[[405.6,721.5],[472.4,647],[480.7,632.9],[483.5,616.3],[476.4,601.2],[464.8,591.6],[444,583.8],[424.1,580.6],[404.9,581.7],[387,587],[347.8,610.4],[311.6,646.1],[297.7,655.3],[267.2,662],[250.7,661.7],[221,651.7],[189.2,629.7],[163.8,595.7],[153.6,566.8],[146.6,-287.8],[151.9,-300.8],[162.2,-307.3],[393,-304.3],[420.8,-310.7],[463.4,-350.7],[477.5,-370.5],[496.1,-410.5],[504,-463.8],[503.1,-480.9],[467.7,-489.8],[451,-507.3],[447.9,-525.7],[449.4,-539.2],[489,-613.1],[485.2,-633.7],[465,-647],[427.4,-651.2],[146,-658.3],[42,-673.3],[7.6,-689.8],[-30.3,-728.6],[-62.9,-793.2],[-112.7,-909.5],[-144.7,-943],[-177.9,-965.7],[-211.6,-978.1],[-264.4,-995],[-324.3,-1006.9],[-340.3,-999],[-346.4,-978.6],[-360.4,-949.6],[-453.4,-772.3],[-529.9,-639.4],[-566.6,-556.6],[-621.7,-370.5],[-632.4,-319.2],[-650,-191.1],[-654.6,-93.7],[-652.8,193.7],[-664.7,518.3],[-671.7,868.2],[-658.3,878.9],[-639.7,878.6],[-626.1,883.8],[-595.3,914.4],[-568.4,929.6],[-532.6,936.6],[-376.8,939.9],[76.7,937.4],[213.9,914.8],[246.9,897.4]],"len":6201},"lusail":{"pts":[[-459.5,295.1],[-675.2,-95.9],[-679.2,-116.4],[-676.6,-137.6],[-668.9,-154.1],[-656.7,-166.1],[-638,-177.1],[-616.6,-180.4],[-596.4,-176.7],[-441.8,-83.5],[-427,-79.5],[-407.5,-78.8],[-385.1,-85.3],[-367,-102.1],[-356.7,-120.5],[-354.1,-139],[-357.7,-272.9],[-355.5,-291.1],[-342.5,-321.9],[-111.3,-577],[-99.1,-586.8],[-62.2,-593.5],[-43.9,-588.7],[-29.5,-580.3],[36,-518.2],[43.4,-505],[46.7,-487],[41.6,-456],[32,-442.1],[-111.3,-285.8],[-117.5,-274.4],[-117.9,-262.1],[-107.6,-243.1],[-97.2,-236.5],[-82.9,-234.7],[190.3,-342.9],[206.6,-344.6],[226.8,-341.8],[243.8,-334.1],[257.1,-320.9],[265.2,-304.1],[268.1,-272.9],[263.3,-259],[253.1,-242.8],[225,-219.1],[185.2,-169.4],[170.2,-142.9],[158,-111.8],[137.4,-37.4],[126.8,-24],[115.3,-15.5],[99.9,-8.6],[68.3,-1],[-42.4,25.8],[-64.4,41.5],[-69.9,55.4],[-72.1,68.9],[-69.6,89.2],[-27.6,136],[13.3,166.9],[56,191],[99.4,206.4],[142.8,215.6],[185.2,219.2],[444.2,191.4],[463.7,195.5],[486.2,206.1],[503.5,219.2],[519.6,241.1],[569,332.2],[573,347.9],[570.8,377.1],[484,518.8],[474.3,528],[445.3,538.9],[425.4,538.1],[180.9,489.2],[163.5,489.2],[146.3,494.2],[131.6,504.2],[121.2,516.9],[-49,845.7],[-62.6,861.4],[-78.1,870.9],[-100.5,874.5],[-117.5,872.6],[-134.1,865.7],[-151,851.1]],"len":5380},"yasmarina":{"pts":[[-12.9,-67.8],[226.9,-100.1],[239.6,-104.3],[249.1,-114.1],[255.7,-127.7],[256.9,-141.2],[215,-317.4],[208.4,-335.1],[199.4,-348.1],[171.8,-366.8],[103.8,-387.8],[64.4,-410.6],[29.3,-449.4],[18.9,-473.9],[14.9,-512.9],[43.6,-626.8],[49.6,-674.5],[47.2,-737.9],[16,-984.4],[11.2,-1004.4],[-8.2,-1023.6],[-24.1,-1027],[-41,-1022.3],[-56.4,-999.5],[-71.3,-955.5],[-85.4,-891.8],[-278.2,-322.5],[-360.7,-53.2],[-406.3,81.2],[-406.3,95.4],[-344.8,96.4],[-311.9,201.6],[-285.8,259.9],[-258.9,298.7],[-228.3,334],[-189.8,366.9],[10.6,524.7],[79,570.6],[166.8,615.8],[321.5,685.1],[357.9,681.5],[375.1,671.6],[390.3,654.3],[401.8,617.7],[400.2,598.7],[390.9,571.5],[371.5,548.7],[342.5,532.8],[118.7,511.2],[16.8,450.5],[1.2,435.6],[-5.5,418.6],[-27,318.8],[-20.6,305.6],[63.5,292.1],[78.3,285.4],[90.5,267.8],[91.9,253.8],[92.1,184.7],[79.6,165.8],[54.9,158.7],[25.8,156.5],[-150.5,182.2],[-181.8,182.5],[-198.9,179.5],[-210.7,175.6],[-226.6,159.9],[-293.1,44.4],[-301.3,19.4],[-302.6,-7.3],[-287,-28.1]],"len":5281}};
for (const c of CIRCUITS) { const R = REAL_TRACKS[c.id]; if (R) { c.pts = R.pts; c.targetLen = R.len; c.start0 = true; c.smooth = c.street ? 90 : 110; c.real = true; } }
DEFAULT_TRACK.id = 'lakeside'; DEFAULT_TRACK.country = 'Fictional';
{ const ORDER = ['lakeside','melbourne','shanghai','suzuka','bahrain','jeddah','miami','montreal','monaco','barcelona','redbullring','silverstone','spa','hungaroring','zandvoort','monza','madrid','baku','singapore','cota','mexico','interlagos','lasvegas','lusail','yasmarina']; CIRCUITS.sort((a, b) => ORDER.indexOf(a.id) - ORDER.indexOf(b.id)); }


// =====================================================================
//  TRACK SCENE BUILDER (meshes + collision)
// =====================================================================
class SpatialGrid {
constructor(cell) { this.cell = cell; this.map = new Map(); }
key(x, z) { return Math.floor(x / this.cell) + ',' + Math.floor(z / this.cell); }
add(x, z, v) { const k = this.key(x, z); let a = this.map.get(k); if (!a) { a = []; this.map.set(k, a); } a.push(v); }
near(x, z) { const cx = Math.floor(x / this.cell), cz = Math.floor(z / this.cell); const out = []; for (let i = -1; i <= 1; i++) for (let j = -1; j <= 1; j++) { const a = this.map.get((cx + i) + ',' + (cz + j)); if (a) for (const v of a) out.push(v); } return out; }
}

const COL = {
white: [235, 235, 235], red: [205, 20, 20], line: [240, 240, 240], black: [20, 20, 22], grey: [120, 124, 128], dgrey: [60, 62, 66],
blue: [30, 70, 200], gravel: [255, 255, 255], trunk: [90, 62, 40], leaf1: [42, 92, 40], leaf2: [58, 112, 46], yellow: [240, 200, 20], green: [30, 170, 60]
};

function buildTrackScene(app, td) {
const root = new pc.Entity('F1 Track');
const N = td.N, hw = td.hw;
let P3H = false; const P3 = (i, off, y) => { const ii = td.idx(i); const p = td.pointAt(ii, off); return [p[0], y + (P3H && td.h ? td.h[ii] : 0), p[1]]; };

// ---- per-sample zone masks ----
const curbL = new Uint8Array(N), curbR = new Uint8Array(N), gravL = new Uint8Array(N), gravR = new Uint8Array(N);
for (const c of td.cornersRaw) {
if (c.kmax < 1 / 220) continue;
const a = c.start - 8, b = c.end + 8; let len = td.fwd(td.idx(a), td.idx(b));
for (let j = 0; j <= len; j++) { const i = td.idx(a + j); curbL[i] = 1; curbR[i] = 1; }
if (c.radius < 140 && !td.def.street) {
const ga = c.start - 4, gb = c.end + 30; len = td.fwd(td.idx(ga), td.idx(gb));
for (let j = 0; j <= len; j++) { const i = td.idx(ga + j); if (c.dir === 'L') gravR[i] = 1; else gravL[i] = 1; }
}
}
// pit lane lateral position
const pitLen = td.fwd(td.pitFrom, td.pitTo); const ramp = 25;
const pitLat = new Float32Array(N).fill(NaN);
for (let j = 0; j <= pitLen; j++) {
const i = td.idx(td.pitFrom + j); const r = Math.min(1, j / ramp, (pitLen - j) / ramp); const sm = r * r * (3 - 2 * r);
pitLat[i] = td.pitSide * (hw + 1 + (Math.abs(td.pitOff) - hw - 1) * sm);
}
td.pitLat = pitLat; td.curbL = curbL; td.curbR = curbR; td.gravL = gravL; td.gravR = gravR;

// ---- wall offsets ----
const grid = new SpatialGrid(30); for (let i = 0; i < N; i += 2) grid.add(td.c[i][0], td.c[i][1], i);
const wallOff = [new Float32Array(N), new Float32Array(N)]; // [left, right]
for (let i = 0; i < N; i++) {
let L = hw + 12, R = hw + 12;
if (gravL[i]) L = hw + 24; if (gravR[i]) R = hw + 24;
if (Math.abs(td.k[i]) > 1 / 200) { if (td.k[i] > 0 && !gravL[i]) L = hw + 7; if (td.k[i] < 0 && !gravR[i]) R = hw + 7; }
if (td.def.street) { L = R = hw + td.def.street; if (Math.abs(td.k[i]) > 1 / 60) { if (td.k[i] > 0) R = hw + td.def.street + 3; else L = hw + td.def.street + 3; } }
if (!isNaN(pitLat[i])) { if (td.pitSide > 0) L = Math.max(L, hw + 17); else R = Math.max(R, hw + 17); }
wallOff[0][i] = L; wallOff[1][i] = R;
}
for (let s = 0; s < 2; s++) { // smooth
for (let it = 0; it < 3; it++) { const w = wallOff[s]; const c = Float32Array.from(w); for (let i = 0; i < N; i++) { let a = 0; for (let j = -8; j <= 8; j++) a += Math.max(c[td.idx(i + j)], j === 0 ? 0 : 0); w[i] = Math.max(c[i] * 0.4 + a / 17 * 0.6, hw + Math.min(6, td.def.street || 6)); } }
}
// inside of tight corners: the wall can never sit further in than the corner's own radius, or it folds across the road
for (let s = 0; s < 2; s++) { const sg = s === 0 ? 1 : -1; for (let i = 0; i < N; i++) { let km = 0; for (let j = -12; j <= 12; j++) { const kk = td.k[td.idx(i + j)] * sg; if (kk > km) km = kk; } if (km > 1e-4) { const lim = Math.max(hw + 2.5, 0.72 / km); if (wallOff[s][i] > lim) wallOff[s][i] = lim; } } }
const sepIdx = Math.ceil(70 / td.ds);
for (let s = 0; s < 2; s++) {
const sign = s === 0 ? 1 : -1;
for (let i = 0; i < N; i++) {
for (let guard = 0; guard < 20; guard++) {
const p = td.pointAt(i, sign * wallOff[s][i]); let bad = false;
for (const j of grid.near(p[0], p[1])) { const di = Math.min(td.fwd(i, j), td.fwd(j, i)); if (di < sepIdx) continue; const c = td.c[j]; if (Math.hypot(c[0] - p[0], c[1] - p[1]) < hw + 7) { bad = true; break; } }
if (!bad || wallOff[s][i] <= hw + 3.5) break; wallOff[s][i] -= 1.5;
}
}
}
td.wallOff = wallOff;

// ---- bounds / ground ----
let minx = 1e9, maxx = -1e9, minz = 1e9, maxz = -1e9;
for (const c of td.c) { minx = Math.min(minx, c[0]); maxx = Math.max(maxx, c[0]); minz = Math.min(minz, c[1]); maxz = Math.max(maxz, c[1]); }
const M = 500; minx -= M; maxx += M; minz -= M; maxz += M; td.bounds = { minx, maxx, minz, maxz };
td.hf = makeHF(td, CUR_THEME); HF_BUILD = td.hf; HF = td.hf; const HC = (x, z) => hfSample(td.hf, x, z);
const texG = texGrass(app);
{
const mb = new MB(); const W = maxx - minx, H = maxz - minz, rep = 40;
const GC = 15; const tg_ = new SpatialGrid(40); for (let i = 0; i < N; i += 3) tg_.add(td.c[i][0], td.c[i][1], i);
const nearT_ = (x, z) => { for (const j of tg_.near(x, z)) { const c = td.c[j]; if (Math.abs(c[0] - x) < 34 && Math.abs(c[1] - z) < 34) return true; } return false; };
const gq_ = (gx, gz, x1, z1) => mb.quad([gx, 0, z1], [x1, 0, z1], [x1, 0, gz], [gx, 0, gz], [255, 255, 255], [[(gx - minx) / rep, (maxz - z1) / rep], [(x1 - minx) / rep, (maxz - z1) / rep], [(x1 - minx) / rep, (maxz - gz) / rep], [(gx - minx) / rep, (maxz - gz) / rep]]);
const OD_ = osmData(td), SGd_ = OD_ ? OD_.grid : null, scg_ = td._sc || 1; const mbF_ = new MB();
const SW_ = SGd_ ? (SGd_.nx - 1) * SGd_.cell * scg_ : 1, SH_ = SGd_ ? (SGd_.nz - 1) * SGd_.cell * scg_ : 1, SX_ = SGd_ ? SGd_.x0 * scg_ : 0, SZ_ = SGd_ ? SGd_.z0 * scg_ : 0;
const fq_ = (gx, gz, x1, z1) => { const U = x => (x - SX_) / SW_, V = z => (z - SZ_) / SH_; mbF_.quad([gx, 0, z1], [x1, 0, z1], [x1, 0, gz], [gx, 0, gz], [255, 255, 255], [[U(gx), V(z1)], [U(x1), V(z1)], [U(x1), V(gz)], [U(gx), V(gz)]]); };
for (let gx = minx; gx < maxx; gx += GC) for (let gz = minz; gz < maxz; gz += GC) { const x1 = Math.min(maxx, gx + GC), z1 = Math.min(maxz, gz + GC); if (SGd_ && !nearT_((gx + x1) / 2, (gz + z1) / 2)) { fq_(gx, gz, x1, z1); continue; } if (nearT_((gx + x1) / 2, (gz + z1) / 2)) { const sx = (x1 - gx) / 3, sz = (z1 - gz) / 3; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) (SGd_ ? fq_ : gq_)(gx + a * sx, gz + b * sz, gx + (a + 1) * sx, gz + (b + 1) * sz); } else gq_(gx, gz, x1, z1); } // finer ground next to the road so hills never cut through it
const gmat_ = makeMaterial({ map: td.def.street && SGd_ ? texPaving(app) : texG, gloss: 0.15, cull: true }); gmat_.update(); // terrain always draws behind the road, curbs and gravel (no flicker)
if (mb.count) { const e = meshEntity(app, 'Grass', mb, gmat_, { uv: true }); root.addChild(e); }
if (mbF_.count) { const fm_ = makeMaterial({ map: texG, gloss: 0.12, cull: true }); fm_.diffuseMapTiling = new pc.Vec2(SW_ / rep, SH_ / rep); fm_.update(); root.addChild(meshEntity(app, 'Satellite Ground', mbF_, fm_, { uv: true })); fm_._detTile = new pc.Vec2(SW_ / 9, SH_ / 9); fm_.diffuse = new pc.Color(0.84, 0.86, 0.82); fm_.update(); loadSatellite(app, td, fm_, td.def.street ? null : gmat_, texG); }
// ground collision: one triangle mesh that follows the road surface exactly (hills, bridges, hairpins)
const gm = new MB(); gm.noHF = true;
for (let i = 0; i < N; i++) {
const i1 = td.idx(i + 1); const side = (j, s2) => { const pl = !isNaN(td.pitLat[j]) && Math.sign(td.pitLat[j]) === (s2 === 0 ? 1 : -1) ? Math.abs(td.pitLat[j]) + td.pitHalf + 4 : 0; return Math.max(wallOff[s2][j] + 4, pl); };
const L0 = side(i, 0), L1 = side(i1, 0), R0 = side(i, 1), R1 = side(i1, 1); const h0 = td.h[i], h1 = td.h[i1];
const A = td.pointAt(i, L0), B = td.pointAt(i1, L1), C = td.pointAt(i1, -R1), D = td.pointAt(i, -R0), M0 = td.pointAt(i, 0), M1 = td.pointAt(i1, 0);
gm.quad([M0[0], h0, M0[1]], [M1[0], h1, M1[1]], [B[0], h1, B[1]], [A[0], h0, A[1]], [0, 0, 0]);
gm.quad([D[0], h0, D[1]], [C[0], h1, C[1]], [M1[0], h1, M1[1]], [M0[0], h0, M0[1]], [0, 0, 0]);
}
{ const mesh = gm.toMesh(app.graphicsDevice, false); const node = new pc.GraphNode('groundMesh'); const mi = new pc.MeshInstance(mesh, new pc.StandardMaterial(), node); const model = new pc.Model(); model.graph = node; model.meshInstances = [mi];
const ge = new pc.Entity('Ground Collision'); ge.addComponent('collision', { type: 'mesh', model }); ge.addComponent('rigidbody', { type: 'static', friction: 0.6, restitution: 0.05 }); root.addChild(ge); }
}
// ---- asphalt ----
const texA = texAsphalt(app);
{
const mb = new MB(); mb.noHF = true; P3H = true; let s = 0;
for (let i = 0; i < N; i++) {
const i1 = i + 1; const s1 = s + td.ds;
mb.quad(P3(i, hw, 0.02), P3(i, -hw, 0.02), P3(i1, -hw, 0.02), P3(i1, hw, 0.02), [255, 255, 255], [[s / 12, 0], [s / 12, 1], [s1 / 12, 1], [s1 / 12, 0]]);
s = s1;
}
// pit lane surface
for (let j = 0; j < pitLen; j++) {
const i = td.idx(td.pitFrom + j), i1 = td.idx(i + 1); const a = pitLat[i], b = pitLat[i1];
mb.quad(P3(i, a + td.pitHalf, 0.018), P3(i, a - td.pitHalf, 0.018), P3(i1, b - td.pitHalf, 0.018), P3(i1, b + td.pitHalf, 0.018), [235, 235, 235], [[0, 0], [0, 1], [0.15, 1], [0.15, 0]]);
}
root.addChild(meshEntity(app, 'Asphalt', mb, makeMaterial({ map: texA, gloss: 0.25, cull: true }), { uv: true }));
}
// ---- gravel ----
{
const mb = new MB(); mb.noHF = true; const texGr = texGravel(app);
for (let s = 0; s < 2; s++) {
const m = s === 0 ? gravL : gravR, sign = s === 0 ? 1 : -1;
for (let i = 0; i < N; i++) {
if (!m[i] || !m[td.idx(i + 1)]) continue; const o0 = hw + 1.6, o1 = Math.min(hw + 19, wallOff[s][i] - 1.5);
const a = P3(i, sign * o0, 0.06), b = P3(i, sign * o1, 0.06), c = P3(i + 1, sign * o1, 0.06), d = P3(i + 1, sign * o0, 0.06);
mb.quad(a, b, c, d, [255, 255, 255], [[0, 0], [1, 0], [1, 0.4], [0, 0.4]]);
}
}
if (mb.count) root.addChild(meshEntity(app, 'Gravel', mb, makeMaterial({ map: texGr, gloss: 0.05, cull: true }), { uv: true }));
}
// ---- curbs, lines, markings (vertex colours) ----
{
const mb = new MB(); mb.noHF = true;
for (let i = 0; i < N; i++) {
const i1 = i + 1;
// white edge lines
mb.quad(P3(i, hw - 0.1, 0.03), P3(i, hw - 0.4, 0.03), P3(i1, hw - 0.4, 0.03), P3(i1, hw - 0.1, 0.03), COL.line);
mb.quad(P3(i, -hw + 0.4, 0.03), P3(i, -hw + 0.1, 0.03), P3(i1, -hw + 0.1, 0.03), P3(i1, -hw + 0.4, 0.03), COL.line);
const stripe = Math.floor(i / 1) % 2 === 0 ? COL.red : COL.white;
if (curbL[i]) { mb.quad(P3(i, hw + 1.5, 0.05), P3(i, hw, 0.07), P3(i1, hw, 0.07), P3(i1, hw + 1.5, 0.05), stripe); mb.quad(P3(i, hw + 1.5, 0.0), P3(i, hw + 1.5, 0.05), P3(i1, hw + 1.5, 0.05), P3(i1, hw + 1.5, 0.0), stripe); }
if (curbR[i]) { mb.quad(P3(i, -hw, 0.07), P3(i, -hw - 1.5, 0.05), P3(i1, -hw - 1.5, 0.05), P3(i1, -hw, 0.07), stripe); mb.quad(P3(i, -hw - 1.5, 0.05), P3(i, -hw - 1.5, 0.0), P3(i1, -hw - 1.5, 0.0), P3(i1, -hw - 1.5, 0.05), stripe); }
}
// start line + chequered band
const si = td.startIdx;
for (let r = 0; r < 2; r++) for (let k = 0; k < 14; k++) {
const o0 = hw - k * (td.width / 14), o1 = o0 - td.width / 14; const col = (k + r) % 2 === 0 ? COL.white : COL.black;
const a = td.pointAt(si, o0), b = td.pointAt(si, o1); const t = td.t[si]; const z0 = r * 0.8, z1 = z0 + 0.8;
mb.quad([a[0] + t[0] * z1, 0.035, a[1] + t[1] * z1], [b[0] + t[0] * z1, 0.035, b[1] + t[1] * z1], [b[0] + t[0] * z0, 0.035, b[1] + t[1] * z0], [a[0] + t[0] * z0, 0.035, a[1] + t[1] * z0], col);
}
// grid slots
for (const gs of td.grid) {
const i = gs.idx, t = td.t[i]; const c = td.pointAt(i, gs.off);
const mk = (o0, o1, f0, f1) => { const n = td.n[i]; const A = (o, f) => [c[0] + n[0] * o + t[0] * f, 0.035, c[1] + n[1] * o + t[1] * f]; mb.quad(A(o0, f1), A(o1, f1), A(o1, f0), A(o0, f0), COL.white); };
mk(1.3, -1.3, 0.6, 0.9); mk(1.3, 1.0, -1.5, 0.9); mk(-1.0, -1.3, -1.5, 0.9);
}
// DRS activation line (dashed) and detection line
for (const [di, w] of [[td.drsStart, 0.3], [td.drsDetect, 0.15]]) for (let k = 0; k < 7; k++) {
const o0 = hw - k * 2 - 0.3, o1 = o0 - 1.2; const a = td.pointAt(di, o0), b = td.pointAt(di, o1), t = td.t[di];
mb.quad([a[0] + t[0] * w, 0.034, a[1] + t[1] * w], [b[0] + t[0] * w, 0.034, b[1] + t[1] * w], [b[0], 0.034, b[1]], [a[0], 0.034, a[1]], COL.white);
}
// pit lane lines, boxes
for (let j = 0; j < pitLen; j++) {
const i = td.idx(td.pitFrom + j), i1 = td.idx(i + 1); const a = pitLat[i], b = pitLat[i1]; const inner = -td.pitSide;
mb.quad(P3(i, a + inner * td.pitHalf, 0.03), P3(i, a + inner * (td.pitHalf - 0.25), 0.03), P3(i1, b + inner * (td.pitHalf - 0.25), 0.03), P3(i1, b + inner * td.pitHalf, 0.03), COL.white);
if (j > ramp && j < pitLen - ramp && j % 2 === 0) mb.quad(P3(i, a + 0.1, 0.031), P3(i, a - 0.1, 0.031), P3(i1, b - 0.1, 0.031), P3(i1, b + 0.1, 0.031), COL.yellow);
}
for (let k = -4; k <= 4; k++) {
const i = td.idx(td.pitBox + k * 6); const a = pitLat[i]; if (isNaN(a)) continue; const outer = td.pitSide;
const col = k === 0 ? [225, 6, 0] : [70, 70, 75];
for (let q = -2; q < 2; q++) mb.quad(P3(i + q, a + outer * 4.2, 0.032), P3(i + q, a + outer * 1.0, 0.032), P3(i + q + 1, a + outer * 1.0, 0.032), P3(i + q + 1, a + outer * 4.2, 0.032), col);
}
root.addChild(meshEntity(app, 'Markings', mb, makeMaterial({ gloss: 0.3 })));
}
P3H = false;
// ---- barriers (+ collision) ----
{
const mb = new MB(); const H = 1.05, T = 0.5; const bv = new MB(); const ROW = (k) => [k * 0.25 + 0.005, k * 0.25 + 0.245];
const colRoot = new pc.Entity('Barrier Collision'); root.addChild(colRoot);
const step = 2;
for (let s = 0; s < 2; s++) {
const sign = s === 0 ? 1 : -1;
for (let i = 0; i < N; i += step) {
const i1 = td.idx(i + step); const o0 = sign * wallOff[s][i], o1 = sign * wallOff[s][i1];
if (td.crossLow && td.crossLow[i]) continue; const hA = td.h[i], hB = td.h[i1]; mb.yAdd = hA;
const a = td.pointAt(i, o0), b = td.pointAt(i1, o1); const ao = td.pointAt(i, o0 + sign * T), bo = td.pointAt(i1, o1 + sign * T);
if (!td._fg) { td._fg = new SpatialGrid(25); for (let q = 0; q < N; q++) td._fg.add(td.c[q][0], td.c[q][1], q); }
{ let fold = false; for (const P of [a, b, [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]]) { for (const q of td._fg.near(P[0], P[1])) { const c = td.c[q]; if ((c[0] - P[0]) ** 2 + (c[1] - P[1]) ** 2 < (hw + 0.8) ** 2 && Math.abs(td.h[q] - hA) < 3) { fold = true; break; } } if (fold) break; } if (fold) continue; } // never draw a wall that would stand on the road
const tecpro = (s === 0 ? gravL[i] : gravR[i]) || Math.abs(td.k[i]) > 1 / 150;
const street = !!td.def.street; const W = [255, 255, 255];
const fr = (k, y0, y1, oIn) => { const ai = td.pointAt(i, o0 - sign * (oIn || 0)), bi = td.pointAt(i1, o1 - sign * (oIn || 0)); const [v0, v1] = ROW(k); bv.quad([ai[0], y0 + hA, ai[1]], [bi[0], y0 + hB, bi[1]], [bi[0], y1 + hB, bi[1]], [ai[0], y1 + hA, ai[1]], W, [[0, v1], [1, v1], [1, v0], [0, v0]]); };
const topq = (y, k) => { const [v0] = ROW(k); bv.quad([a[0], y + hA, a[1]], [b[0], y + hB, b[1]], [bo[0], y + hB, bo[1]], [ao[0], y + hA, ao[1]], [190, 190, 190], [[0.5, v0], [0.5, v0], [0.5, v0], [0.5, v0]]); };
if (tecpro) { const k = (i / step) % 2 === 0 ? 2 : 3; fr(k, 0, 1.2, 0.35); const ai = td.pointAt(i, o0 - sign * 0.35), bi = td.pointAt(i1, o1 - sign * 0.35); const [v0] = ROW(k); bv.quad([ai[0], 1.2 + hA, ai[1]], [bi[0], 1.2 + hB, bi[1]], [bo[0], 1.2 + hB, bo[1]], [ao[0], 1.2 + hA, ao[1]], W, [[0.1, v0 + 0.01], [0.9, v0 + 0.01], [0.9, v0 + 0.01], [0.1, v0 + 0.01]]); }
else if (street) { fr(1, 0, 1.15); topq(1.15, 1); fr(0, 0.55, 0.9, 0.12); }
else { fr(1, 0, 0.35); fr(0, 0.4, 0.75, 0.15); fr(0, 0.8, 1.15, 0.15); topq(0.35, 1); if ((i / step) % 1 === 0) { const pp = td.pointAt(i, o0 + sign * 0.05); mb.box(pp[0], 0.6, pp[1], 0.12, 1.2, 0.12, [110, 114, 118]); } }
// fence posts
if ((i / step) % 5 === 0) mb.box(ao[0], 2.2, ao[1], 0.12, 4.4, 0.12, COL.dgrey);
// collision every other segment (8m)
const tight = Math.abs(td.k[i]) > 1 / 90 || Math.abs(td.k[td.idx(i + step)]) > 1 / 90 || Math.abs(td.k[td.idx(i + step * 2)]) > 1 / 90;
if (tight || (i / step) % 2 === 0) {
const i2 = td.idx(i + step * (tight ? 1 : 2));
// keep the wall slab from poking into a nearby part of the circuit (Monaco, Singapore, Baku...)
let TH = 3.0; for (const k of [3.0, 2.0, 1.2, 0.7, 0.4]) { TH = k; let clear = true; for (const ii of [i, i2]) { for (const fr of [0.5, 1.0]) { const q = td.pointAt(ii, sign * (wallOff[s][ii] + 2 * k * fr)); for (const j of grid.near(q[0], q[1])) { if (Math.min(Math.abs(j - ii), N - Math.abs(j - ii)) < 4) continue; const c = td.c[j]; if (Math.hypot(c[0] - q[0], c[1] - q[1]) < hw + 1.2) { clear = false; break; } } if (!clear) break; } if (!clear) break; } if (clear) break; }
// on the inside of a corner a straight slab cuts the curve: push it out by the chord sagitta
const km = (td.k[i] + td.k[i2]) / 2; const inner = km * sign > 0; const segL = Math.hypot(td.c[i2][0] - td.c[i][0], td.c[i2][1] - td.c[i][1]) + (tight ? 0.6 : 3);
{ let kmax = 0; for (let jj = i; jj !== td.idx(i2 + 1); jj = td.idx(jj + 1)) kmax = Math.max(kmax, Math.abs(td.k[jj])); if (inner && 1 / Math.max(1e-4, kmax) < wallOff[s][i] + 3) continue; }
const Rw = Math.max(2, 1 / Math.max(1e-4, Math.abs(km)) - wallOff[s][i]); const sag = inner ? Math.min(2, (segL / 2) * (segL / 2) / (2 * Rw)) : 0;
const p0 = td.pointAt(i, sign * (wallOff[s][i] + TH + sag)), p2 = td.pointAt(i2, sign * (wallOff[s][i2] + TH + sag));
const len = Math.hypot(p2[0] - p0[0], p2[1] - p0[1]); const e = new pc.Entity('w'); e.tyreWall = tecpro;
e.addComponent('collision', { type: 'box', halfExtents: new pc.Vec3(TH, 9, len / 2 + (tight || TH < 3 ? 0.3 : 1.5)) });
e.addComponent('rigidbody', { type: 'static', friction: tecpro ? 0.75 : 0.55, restitution: tecpro ? 0.01 : 0.03 });
e.setPosition((p0[0] + p2[0]) / 2, 7.0 + (td.h[i] + td.h[i2]) / 2, (p0[1] + p2[1]) / 2);
e.setEulerAngles(0, Math.atan2(p2[0] - p0[0], p2[1] - p0[1]) * 180 / Math.PI, 0);
colRoot.addChild(e);
}
}
}
// pit wall (low concrete with collision)
for (let j = ramp + 2; j < pitLen - ramp - 2; j += 2) {
const i = td.idx(td.pitFrom + j), i1 = td.idx(i + 2); const o = td.pitSide * (hw + 3.2);
const a = td.pointAt(i, o), b = td.pointAt(i1, o), ao = td.pointAt(i, o + td.pitSide * 0.6), bo = td.pointAt(i1, o + td.pitSide * 0.6);
mb.hexa([[a[0], 0, a[1]], [b[0], 0, b[1]], [bo[0], 0, bo[1]], [ao[0], 0, ao[1]], [a[0], 1.1, a[1]], [b[0], 1.1, b[1]], [bo[0], 1.1, bo[1]], [ao[0], 1.1, ao[1]]], (j / 2) % 2 ? COL.white : [200, 200, 200], true);
if (j % 4 === 0) {
const i2 = td.idx(i + 4), c0 = td.pointAt(i, o + td.pitSide * 0.3), c2 = td.pointAt(i2, o + td.pitSide * 0.3); const len = Math.hypot(c2[0] - c0[0], c2[1] - c0[1]);
const e = new pc.Entity('pw'); e.addComponent('collision', { type: 'box', halfExtents: new pc.Vec3(0.6, 6, len / 2 + 0.8) }); e.addComponent('rigidbody', { type: 'static', friction: 0.55, restitution: 0.03 });
e.setPosition((c0[0] + c2[0]) / 2, 5.0 + td.h[i], (c0[1] + c2[1]) / 2); e.setEulerAngles(0, Math.atan2(c2[0] - c0[0], c2[1] - c0[1]) * 180 / Math.PI, 0); colRoot.addChild(e);
}
}
mb.yAdd = 0; mb.noHF = true; bv.noHF = true;
// bridge deck + pillars where the circuit crosses over itself
if (td.crossHigh) { const bd = new MB(); bd.noHF = true; for (let i = 0; i < N; i += 2) { if (!td.crossHigh[i]) continue; const i1 = td.idx(i + 2); const w0 = Math.max(wallOff[0][i], hw + 1) + 0.6, w1 = Math.max(wallOff[1][i], hw + 1) + 0.6; const A = td.pointAt(i, w0), B = td.pointAt(i1, w0), C = td.pointAt(i1, -w1), D = td.pointAt(i, -w1); const h0 = td.h[i], h1 = td.h[i1]; bd.quad([D[0], h0 - 1.6, D[1]], [C[0], h1 - 1.6, C[1]], [B[0], h1 - 1.6, B[1]], [A[0], h0 - 1.6, A[1]], [150, 150, 146]); bd.quad([A[0], h0 - 1.6, A[1]], [B[0], h1 - 1.6, B[1]], [B[0], h1, B[1]], [A[0], h0, A[1]], [176, 174, 168]); bd.quad([C[0], h1 - 1.6, C[1]], [D[0], h0 - 1.6, D[1]], [D[0], h0, D[1]], [C[0], h1, C[1]], [176, 174, 168]); if (i % 10 === 0) for (const P of [A, D]) { const lo = hfSample(td.hf, P[0], P[1]); bd.box(P[0], (lo + h0 - 1.6) / 2, P[1], 1.2, Math.max(0.5, h0 - 1.6 - lo), 1.2, [160, 158, 152]); } } root.addChild(meshEntity(app, 'Bridge', bd, makeMaterial({ gloss: 0.3 }), { castShadows: true })); }
root.addChild(meshEntity(app, 'Barriers', mb, makeMaterial({ gloss: 0.35 }), { castShadows: false }));
root.addChild(meshEntity(app, 'Barrier Faces', bv, makeMaterial({ map: texBarrier(app), gloss: 0.55, metal: 0.25 }), { uv: true, castShadows: true }));
}
// ---- buildings: pit garages, grandstands ----
{
const mb = new MB(); const mbC = new MB();
const gOff = td.pitSide * (Math.abs(td.pitOff) + td.pitHalf + 1.5);
for (let j = ramp; j < pitLen - ramp; j += 3) {
const i = td.idx(td.pitFrom + j), i1 = td.idx(i + 3);
const a = td.pointAt(i, gOff), b = td.pointAt(i1, gOff), ao = td.pointAt(i, gOff + td.pitSide * 16), bo = td.pointAt(i1, gOff + td.pitSide * 16);
const team = TEAMS[Math.floor(j / 15) % TEAMS.length].c1; const tc = hexToRgb(team);
mb.hexa([[a[0], 0, a[1]], [b[0], 0, b[1]], [bo[0], 0, bo[1]], [ao[0], 0, ao[1]], [a[0], 7, a[1]], [b[0], 7, b[1]], [bo[0], 7, bo[1]], [ao[0], 7, ao[1]]], [225, 228, 232], true);
// garage door (dark) and team-coloured fascia
const a1 = td.pointAt(i, gOff - td.pitSide * 0.05), b1 = td.pointAt(i1, gOff - td.pitSide * 0.05);
mb.quad([a1[0], 0.01, a1[1]], [b1[0], 0.01, b1[1]], [b1[0], 4.5, b1[1]], [a1[0], 4.5, a1[1]], [30, 32, 36]);
mb.quad([a1[0], 5.2, a1[1]], [b1[0], 5.2, b1[1]], [b1[0], 6.6, b1[1]], [a1[0], 6.6, a1[1]], tc);
}
// grandstands on the opposite side of the main straight + outside of T1
const stands = td.stands = [];
const sSide = -td.pitSide;
stands.push({ from: td.idx(td.straight.s + 20), to: td.idx(td.straight.s + td.straight.len - 30), side: sSide });
const big = td.corners.filter(c => c.radius < 80).slice(0, 3);
for (const c of big) stands.push({ from: td.idx(c.start - 20), to: td.idx(c.end + 10), side: c.dir === 'L' ? -1 : 1 });
{ const FT0 = featData(td); if (FT0 && FT0.stands) { const sc0 = td._sc || 1; let nNear = 0; for (const S of FT0.stands) { if (S.stadium) continue; let cx = 0, cz = 0, n = S.p.length / 2, mx = 1e9, Mx = -1e9; for (let k = 0; k < S.p.length; k += 2) { cx += S.p[k] * sc0; cz += S.p[k + 1] * sc0; mx = Math.min(mx, S.p[k]); Mx = Math.max(Mx, S.p[k]); } cx /= n; cz /= n; if (Mx - mx < 15) continue; let b = 1e9; for (let i = 0; i < td.N; i += 4) { const c = td.c[i]; b = Math.min(b, (c[0] - cx) ** 2 + (c[1] - cz) ** 2); } if (b < 150 * 150) nNear++; } if (nNear >= 4) stands.length = 0; } } // real grandstands from the map replace the generic ones only where the map really has them next to the track // the real grandstands come from the map instead
for (const st of stands) {
const len = td.fwd(st.from, st.to);
for (let j = 0; j < len; j += 4) {
const i = td.idx(st.from + j), i1 = td.idx(i + 4); const s = st.side > 0 ? 0 : 1; const base = wallOff[s][i] + 5, base1 = wallOff[s][i1] + 5;
{ const q0 = td.pointAt(i, st.side * base), q1 = td.pointAt(i, st.side * (base + 15)), q2 = td.pointAt(i1, st.side * (base1 + 15)); if (!trackClear(td, q0[0], q0[1], i, 3) || !trackClear(td, q1[0], q1[1], i, 3) || !trackClear(td, q2[0], q2[1], i, 3)) continue; } // no stand on top of another part of the track
for (let r = 0; r < 8; r++) {
const o0 = st.side * (base + r * 1.6), o1 = st.side * (base1 + r * 1.6); const y0 = 1 + r * 1.1, y1 = y0 + 1.1;
const a = td.pointAt(i, o0), b = td.pointAt(i1, o1), ao = td.pointAt(i, o0 + st.side * 1.6), bo = td.pointAt(i1, o1 + st.side * 1.6);
const cu0 = (Math.floor(j / 4) % 4) * 0.25; // ~14 fans per 8 m row, heads up
mbC.quad([a[0], y0, a[1]], [b[0], y0, b[1]], [b[0], y1, b[1]], [a[0], y1, a[1]], [255, 255, 255], [[cu0, (r + 1) / 8], [cu0 + 0.25, (r + 1) / 8], [cu0 + 0.25, r / 8], [cu0, r / 8]]);
mb.quad([a[0], y1, a[1]], [b[0], y1, b[1]], [bo[0], y1, bo[1]], [ao[0], y1, ao[1]], [150, 150, 155]);
}
const a = td.pointAt(i, st.side * (base + 13)), b = td.pointAt(i1, st.side * (base1 + 13)), a0 = td.pointAt(i, st.side * base), b0 = td.pointAt(i1, st.side * base1);
mb.quad([a[0], 0, a[1]], [b[0], 0, b[1]], [b[0], 13, b[1]], [a[0], 13, a[1]], [110, 112, 118]);
mb.quad([a0[0], 13, a0[1]], [b0[0], 13, b0[1]], [b[0], 13.5, b[1]], [a[0], 13.5, a[1]], [235, 235, 240]);
mb.quad([a0[0], 0, a0[1]], [b0[0], 0, b0[1]], [b0[0], 1, b0[1]], [a0[0], 1, a0[1]], [110, 112, 118]);
{ const f0 = td.pointAt(i, st.side * (base - 2)), f1 = td.pointAt(i1, st.side * (base1 - 2)), k0 = td.pointAt(i, st.side * (base + 14)), k1 = td.pointAt(i1, st.side * (base1 + 14)); mb.quad([f0[0], 15.5, f0[1]], [f1[0], 15.5, f1[1]], [k1[0], 17.5, k1[1]], [k0[0], 17.5, k0[1]], [60, 64, 70]); mb.quad([k0[0], 17.6, k0[1]], [k1[0], 17.6, k1[1]], [f1[0], 15.6, f1[1]], [f0[0], 15.6, f0[1]], [235, 236, 240]); mb.quad([f0[0], 14.9, f0[1]], [f1[0], 14.9, f1[1]], [f1[0], 15.6, f1[1]], [f0[0], 15.6, f0[1]], [226, 98, 43]); if (j % 12 === 0) { const cpos = td.pointAt(i, st.side * (base + 13.2)); mb.box(cpos[0], 8.7, cpos[1], 0.5, 17.4, 0.5, [90, 94, 100]); } }
}
}
root.addChild(meshEntity(app, 'Buildings', mb, makeMaterial({ gloss: 0.3 }), { castShadows: false }));
root.addChild(meshEntity(app, 'Crowd', mbC, makeMaterial({ map: texCrowd(app), gloss: 0.1 }), { uv: true }));
}
// ---- start gantry with lights ----
const lights = [];
{
const mb = new MB(); const si = td.startIdx; const a = td.pointAt(si, hw + 2), b = td.pointAt(si, -hw - 2);
mb.box(a[0], 3.75, a[1], 0.6, 7.5, 0.6, COL.dgrey); mb.box(b[0], 3.75, b[1], 0.6, 7.5, 0.6, COL.dgrey);
const ry = Math.atan2(td.t[si][0], td.t[si][1]);
const c = td.c[si]; mb.box(c[0], 7.2, c[1], td.width + 4.6, 0.7, 0.6, COL.black, ry);
for (let k = 0; k < 5; k++) { const p = td.pointAt(si, 2.4 - k * 1.2); mb.box(p[0] - td.t[si][0] * 0.35, 6.3, p[1] - td.t[si][1] * 0.35, 0.9, 1.6, 0.3, COL.black, ry); }
root.addChild(meshEntity(app, 'Gantry', mb, makeMaterial({ gloss: 0.3 })));
for (let k = 0; k < 5; k++) {
const p = td.pointAt(si, 2.4 - k * 1.2); const grp = [];
for (let r = 0; r < 2; r++) {
const e = new pc.Entity('StartLight'); const m = new pc.StandardMaterial(); m.diffuse = new pc.Color(0.1, 0, 0); m.emissive = new pc.Color(0.05, 0, 0); m.update();
e.addComponent('render', { type: 'sphere', material: m, castShadows: false }); e.setLocalScale(0.32, 0.32, 0.32);
e.setPosition(p[0] - td.t[si][0] * 0.55, 6.75 - r * 0.6 + HC(p[0], p[1]), p[1] - td.t[si][1] * 0.55); root.addChild(e); grp.push(m);
}
lights.push(grp);
}
}
// ---- brake boards and DRS signs (textured) ----
{
const tex = { 3: texText(app, '300', '#fff', '#111'), 2: texText(app, '200', '#fff', '#111'), 1: texText(app, '100', '#fff', '#111'), drs: texText(app, 'DRS', '#111', '#3f3', 256, 128) };
const mbs = { 3: new MB(), 2: new MB(), 1: new MB(), drs: new MB() };
for (const c of td.corners) {
if (c.vIdeal * 3.6 > 170) continue;
const side = c.dir === 'L' ? -1 : 1;
for (const d of [3, 2, 1]) {
const i = td.idx(c.brakeIdx - Math.round(d * 100 / td.ds) + Math.round(40 / td.ds)); const o = side * (hw + 3.5); const p = td.pointAt(i, o); const t = td.t[i], n = td.n[i];
const w = 0.7; const A = [p[0] + n[0] * w, 0.6, p[1] + n[1] * w], B = [p[0] - n[0] * w, 0.6, p[1] - n[1] * w];
mbs[d].quad([A[0], 0.6, A[2]], [B[0], 0.6, B[2]], [B[0], 2.0, B[2]], [A[0], 2.0, A[2]], [255, 255, 255], [[0, 1], [1, 1], [1, 0], [0, 0]]);
}
}
for (const di of [td.drsStart]) for (const side of [1, -1]) {
const p = td.pointAt(di, side * (hw + 4)); const n = td.n[di]; const w = 1.2;
mbs.drs.quad([p[0] + n[0] * w, 1, p[1] + n[1] * w], [p[0] - n[0] * w, 1, p[1] - n[1] * w], [p[0] - n[0] * w, 2.2, p[1] - n[1] * w], [p[0] + n[0] * w, 2.2, p[1] + n[1] * w], [255, 255, 255], [[0, 1], [1, 1], [1, 0], [0, 0]]);
}
for (const k of Object.keys(mbs)) if (mbs[k].count) root.addChild(meshEntity(app, 'Board' + k, mbs[k], makeMaterial({ map: tex[k], gloss: 0.2 }), { uv: true }));
}
// ---- trackside detail: sponsor boards, tyre walls, armco rails, catch fence, run-off paint, rubber, marshal posts, light towers ----
{
const mbS = new MB(), mbT = new MB(), mbF = new MB(), mbD = new MB(), mbR = new MB();
const nS = SPONSORS.length;
for (let s = 0; s < 2; s++) {
const sign = s === 0 ? 1 : -1;
for (let i = 0; i < N; i += 2) {
const i1 = td.idx(i + 2); const w0 = wallOff[s][i], w1 = wallOff[s][i1];
const a = td.pointAt(i, sign * (w0 - 0.02)), b = td.pointAt(i1, sign * (w1 - 0.02));
const tecpro = (s === 0 ? gravL[i] : gravR[i]) || Math.abs(td.k[i]) > 1 / 150;
if (tecpro && !td.def.street) {
// stacked tyre wall in front of the barrier
const at = td.pointAt(i, sign * (w0 - 0.7)), bt = td.pointAt(i1, sign * (w1 - 0.7)); const u = (i / 2) * 0.5;
mbT.quad([at[0], 0, at[1]], [bt[0], 0, bt[1]], [bt[0], 1.0, bt[1]], [at[0], 1.0, at[1]], [255, 255, 255], [[u, 1], [u + 0.5, 1], [u + 0.5, 0], [u, 0]]);
mbT.quad([at[0], 1.0, at[1]], [bt[0], 1.0, bt[1]], [b[0], 1.0, b[1]], [a[0], 1.0, a[1]], [255, 255, 255], [[u, 0.05], [u + 0.5, 0.05], [u + 0.5, 0.06], [u, 0.06]]);
} else {
// armco: two shiny rails
const ar = td.pointAt(i, sign * (w0 - 0.12)), br = td.pointAt(i1, sign * (w1 - 0.12));
for (const y of [0.42, 0.72]) mbD.quad([ar[0], y, ar[1]], [br[0], y, br[1]], [br[0], y + 0.2, br[1]], [ar[0], y + 0.2, ar[1]], [175, 180, 188]);
}
// catch fence (cut-out wire mesh)
const fu = (i / 2) * 1.2;
if (!(td._tunMask || (td._tunMask = (() => { const m = new Uint8Array(N); try { for (const r of tunnelRuns(td)) for (let k = 0; k <= r.n; k++) m[td.idx(r.i0 + k)] = 1; } catch (e) { } return m; })()))[i]) mbF.quad([a[0], 1.05, a[1]], [b[0], 1.05, b[1]], [b[0], 4.25, b[1]], [a[0], 4.25, a[1]], [255, 255, 255], [[fu, 0], [fu + 1.2, 0], [fu + 1.2, 1.0], [fu, 1.0]]);
// sponsor boards on straights, mounted on the barrier
if (Math.abs(td.k[i]) < 1 / 300 && (i % 24) < 16 && !tecpro) {
const k = Math.floor(i / 24 + s * 3) % nS; const v0 = k / nS, v1 = (k + 1) / nS; const seg = (i % 24) / 16, seg1 = seg + 2 / 16;
const as = td.pointAt(i, sign * (w0 - 0.3)), bs = td.pointAt(i1, sign * (w1 - 0.3));
mbS.quad([as[0], 0.15, as[1]], [bs[0], 0.15, bs[1]], [bs[0], 1.0, bs[1]], [as[0], 1.0, as[1]], [255, 255, 255], s === 0 ? [[seg, v1], [seg1, v1], [seg1, v0], [seg, v0]] : [[seg1, v1], [seg, v1], [seg, v0], [seg1, v0]]);
}
}
}
// painted run-off stripes on corner exits (outside)
for (const c of td.cornersRaw) {
if (c.kmax < 1 / 200 || td.def.street) continue; const outside = c.dir === 'L' ? -1 : 1;
for (let j = 0; j < 40; j++) {
const i = td.idx(c.apex + j), i1 = td.idx(i + 1); const s = outside > 0 ? 0 : 1; if ((s === 0 ? gravL[i] : gravR[i])) continue;
const o0 = hw + 1.6, o1 = Math.min(hw + 6.5, wallOff[s][i] - 1); if (o1 <= o0) continue;
const col = Math.floor(j / 2) % 2 ? [190, 30, 30] : [30, 120, 60];
mbR.quad(P3(i, outside * o0, 0.016), P3(i, outside * o1, 0.016), P3(i1, outside * o1, 0.016), P3(i1, outside * o0, 0.016), col);
}
}
// rubbered-in racing line (dark band)
const mbRub = new MB();
for (let i = 0; i < N; i++) { const i1 = td.idx(i + 1); const p = td.rlp[i], q = td.rlp[i1], n = td.n[i], n1 = td.n[i1]; const w = 1.1; mbRub.quad([p[0] + n[0] * w, 0.022, p[1] + n[1] * w], [p[0] - n[0] * w, 0.022, p[1] - n[1] * w], [q[0] - n1[0] * w, 0.022, q[1] - n1[1] * w], [q[0] + n1[0] * w, 0.022, q[1] + n1[1] * w], [10, 10, 12]); }
root.addChild(meshEntity(app, 'Rubber', mbRub, makeMaterial({ gloss: 0.5, opacity: 0.32, cull: true })));
// marshal posts + light towers
const mbP = new MB();
for (let i = 0; i < N; i += Math.round(380 / td.ds)) {
const s = (i / Math.round(380 / td.ds)) % 2 ? 0 : 1; const sign = s === 0 ? 1 : -1; const p = td.pointAt(i, sign * (wallOff[s][i] + 1.6));
mbP.box(p[0], 1.3, p[1], 1.6, 2.6, 1.6, [240, 120, 20]); mbP.box(p[0], 2.65, p[1], 1.9, 0.12, 1.9, [40, 40, 44]);
const fp = td.pointAt(i, sign * (wallOff[s][i] + 0.6)); mbP.box(fp[0], 2.4, fp[1], 0.05, 1.8, 0.05, [200, 200, 200]); mbP.box(fp[0] + 0.3, 3.1, fp[1], 0.6, 0.4, 0.02, [255, 220, 0]);
}
for (let i = 0; i < N; i += Math.round(260 / td.ds)) {
const s = (i / Math.round(260 / td.ds)) % 2 ? 1 : 0; const sign = s === 0 ? 1 : -1; const p = td.pointAt(i, sign * (wallOff[s][i] + 9));
mbP.box(p[0], 11, p[1], 0.5, 22, 0.5, [150, 152, 158]); mbP.box(p[0], 22.4, p[1], 3.2, 1.6, 0.4, [60, 62, 66]);
}
root.addChild(meshEntity(app, 'Sponsors', mbS, makeMaterial({ map: texSponsors(app), gloss: 0.35, cull: true }), { uv: true }));
if (mbT.count) root.addChild(meshEntity(app, 'TyreWalls', mbT, makeMaterial({ map: texTyres(app), gloss: 0.2 }), { uv: true }));
root.addChild(meshEntity(app, 'Armco', mbD, makeMaterial({ gloss: 0.8, metal: 0.8 })));
const fm = new pc.StandardMaterial(); fm.diffuse = new pc.Color(0.75, 0.77, 0.8); fm.opacityMap = texFence(app); fm.opacityMapChannel = 'a'; fm.alphaTest = 0.5; fm.cull = pc.CULLFACE_NONE; fm.metalness = 0.6; fm.useMetalness = true; fm.gloss = 0.5; fm.update();
{ const e = new pc.Entity('CatchFence'); const mesh = mbF.toMesh(app.graphicsDevice, true); e.addComponent('render', { meshInstances: [new pc.MeshInstance(mesh, fm)], castShadows: false }); root.addChild(e); }
if (mbR.count) root.addChild(meshEntity(app, 'RunoffPaint', mbR, makeMaterial({ gloss: 0.3, cull: true })));
root.addChild(meshEntity(app, 'Posts', mbP, makeMaterial({ gloss: 0.4 }), { castShadows: true }));
}
// ---- trees ----
{
const mb = new MB(); const r = mulberry32(1234); let placed = 0;
const TM = (CUR_THEME.trees == null ? 1 : CUR_THEME.trees) * (osmData(td) ? (td.def.street || CUR_THEME.sea ? 0 : 0.2) : 1); for (let t = 0; t < 6000 * Math.max(1, TM) && placed < 900 * TM; t++) {
const x = lerp(minx + 60, maxx - 60, r()), z = lerp(minz + 60, maxz - 60, r()); let ok = true;
for (const j of grid.near(x, z)) { const c = td.c[j]; if (Math.hypot(c[0] - x, c[1] - z) < hw + 45) { ok = false; break; } }
if (!ok || seaTest(td, x, z, 8)) continue; placed++;
const h = 7 + r() * 9, rad = 2 + r() * 2.5, col = r() < 0.5 ? COL.leaf1 : COL.leaf2;
mb.box(x, h * 0.2, z, 0.5, h * 0.4, 0.5, COL.trunk);
const seg = 7; for (let k = 0; k < seg; k++) { const a0 = k / seg * Math.PI * 2, a1 = (k + 1) / seg * Math.PI * 2; mb.tri([x, h, z], [x + Math.cos(a1) * rad, h * 0.3, z + Math.sin(a1) * rad], [x + Math.cos(a0) * rad, h * 0.3, z + Math.sin(a0) * rad], col); }
}
root.addChild(meshEntity(app, 'Trees', mb, makeMaterial({ gloss: 0.1 })));
}
// ---- racing line overlay (toggle) ----
{
const mb = new MB();
for (let i = 0; i < N; i++) {
const i1 = td.idx(i + 1); const dv = td.vIdeal[td.idx(i + 3)] - td.vIdeal[i];
const col = dv < -0.15 ? [230, 30, 30] : dv < 0.02 && td.vIdeal[i] < CAR.vTop - 1 ? [240, 200, 20] : [40, 210, 70];
const p = td.rlp[i], q = td.rlp[i1], n = td.n[i], n1 = td.n[i1]; const w = 0.35;
mb.quad([p[0] + n[0] * w, 0.04, p[1] + n[1] * w], [p[0] - n[0] * w, 0.04, p[1] - n[1] * w], [q[0] - n1[0] * w, 0.04, q[1] - n1[1] * w], [q[0] + n1[0] * w, 0.04, q[1] + n1[1] * w], col);
}
const e = meshEntity(app, 'Racing Line', mb, makeMaterial({ gloss: 0.1, emissive: new pc.Color(0.25, 0.25, 0.25) })); e.enabled = false; root.addChild(e);
root.racingLine = e;
}
app.root.addChild(root);
return { root, lights };
}

// classify the surface under a point (lateral offset lat at centre index i)
function surfaceAt(td, i, lat) {
const a = Math.abs(lat), hw = td.hw;
const pl = td.pitLat ? td.pitLat[i] : NaN;
if (!isNaN(pl) && Math.abs(lat - pl) <= td.pitHalf + 0.2 && a > hw - 0.5) return 'pit';
if (a <= hw + 0.1) return 'road';
const left = lat > 0;
if (a <= hw + 1.6 && (left ? td.curbL[i] : td.curbR[i])) return 'curb';
if (a <= hw + 19 && (left ? td.gravL[i] : td.gravR[i])) return 'gravel';
return 'grass';
}


// =====================================================================
//  TEAMS + CAR MODEL BUILDER
// =====================================================================
const TEAMS = [
{ num: 1, name: 'Claude Racing', short: 'CLR', c1: '#e2622b', c2: '#1b1b1f', c3: '#f4efe6', driver: 'YOU' },
{ name: 'Crimson Corsa', num: 16, short: 'CRC', c1: '#c8102e', c2: '#f5c400', c3: '#111111', driver: 'L. Hartmann' },
{ name: 'Azure Dynamics', num: 44, short: 'AZD', c1: '#1e3fbf', c2: '#e10600', c3: '#f2f2f2', driver: 'K. Sato' },
{ name: 'Teal Storm', num: 63, short: 'TLS', c1: '#00a19c', c2: '#141414', c3: '#d8d8d8', driver: 'D. Moreau' },
{ name: 'Volt Orange', num: 81, short: 'VLT', c1: '#ff8700', c2: '#0b2545', c3: '#ffffff', driver: 'R. Alvarez' },
{ name: 'Emerald Works', num: 14, short: 'EMW', c1: '#00674f', c2: '#cdea00', c3: '#ffffff', driver: 'T. Lindqvist' },
{ name: 'Rosa Veloce', num: 22, short: 'RSV', c1: '#f596c8', c2: '#1a2b5f', c3: '#ffffff', driver: 'J. Okafor' },
{ name: 'Polar GP', num: 31, short: 'PLR', c1: '#ececec', c2: '#d10a0a', c3: '#222222', driver: 'P. Novak' },
{ name: 'Midnight Racing', num: 10, short: 'MDN', c1: '#0b1a33', c2: '#e8b400', c3: '#ffffff', driver: 'S. Brennan' },
{ name: 'Violet Apex', num: 77, short: 'VAP', c1: '#6a2bd9', c2: '#f0f0f0', c3: '#ff3c8e', driver: 'E. Duval' }
];
const COMPOUNDS = {
S: { name: 'SOFT', color: [0.95, 0.1, 0.1], grip: 1.0, wear: 1.7, css: '#ff2a2a' },
M: { name: 'MEDIUM', color: [1.0, 0.82, 0.05], grip: 0.97, wear: 1.0, css: '#ffd400' },
H: { name: 'HARD', color: [0.95, 0.95, 0.95], grip: 0.94, wear: 0.6, css: '#f0f0f0' },
I: { name: 'INTER', color: [0.1, 0.8, 0.25], grip: 0.97, wear: 1.3, css: '#2ee66b', wet: true },
W: { name: 'WET', color: [0.1, 0.45, 1.0], grip: 0.97, wear: 1.1, css: '#2f8bff', wet: true }
};
// wheel layout shared by physics and visuals (car local: +Z forward, +X left, y up, ground ~0)
const WHEELS = [
{ name: 'Front Left Wheel', x: 0.80, z: 1.80, r: 0.36, w: 0.30, front: true },
{ name: 'Front Right Wheel', x: -0.80, z: 1.80, r: 0.36, w: 0.30, front: true },
{ name: 'Back Left Wheel', x: 0.78, z: -1.80, r: 0.36, w: 0.40, front: false },
{ name: 'Back Right Wheel', x: -0.78, z: -1.80, r: 0.36, w: 0.40, front: false }
];

function buildWheel(app, r, w, team, isLeft) {
const e = new pc.Entity('F1 Wheel');
const mb = new MB(); const tyre = [26, 26, 28], rim = [55, 57, 62], c2 = hexToRgb(team.c2);
const seg = 30, h = w / 2, rr = r * 0.62;
for (let k = 0; k < seg; k++) {
const a0 = k / seg * Math.PI * 2, a1 = (k + 1) / seg * Math.PI * 2;
const y0 = Math.cos(a0), z0 = Math.sin(a0), y1 = Math.cos(a1), z1 = Math.sin(a1);
mb.quad([-h, y0 * r, z0 * r], [-h, y1 * r, z1 * r], [h, y1 * r, z1 * r], [h, y0 * r, z0 * r], tyre); // tread
for (const sx of [-1, 1]) {
const x = sx * h, xi = sx * (h - 0.03);
mb.quad([x, y0 * r, z0 * r], [x, y1 * r, z1 * r], [x, y1 * rr * 1.18, z1 * rr * 1.18], [x, y0 * rr * 1.18, z0 * rr * 1.18], tyre); // sidewall
const col = (k % 6 === 0) ? c2 : rim;
mb.tri([xi, 0, 0], [xi, y0 * rr, z0 * rr], [xi, y1 * rr, z1 * rr], col); // wheel cover / rim
}
}
mb.smoothNormals(30);
const body = meshEntity(app, 'tyre', mb, makeMaterial({ gloss: 0.32 }), { castShadows: true });
e.addChild(body);
// compound coloured sidewall ring (material colour changes with compound)
const ring = new MB(); const ringMat = new pc.StandardMaterial(); ringMat.diffuse = new pc.Color(1, 0.82, 0.05); ringMat.gloss = 0.3; ringMat.cull = pc.CULLFACE_NONE; ringMat.update();
for (let k = 0; k < seg; k++) {
const a0 = k / seg * Math.PI * 2, a1 = (k + 1) / seg * Math.PI * 2; const y0 = Math.cos(a0), z0 = Math.sin(a0), y1 = Math.cos(a1), z1 = Math.sin(a1);
if (k % 5 === 4) continue;
for (const sx of [-1, 1]) { const x = sx * (h + 0.004); mb.p.length; ring.quad([x, y0 * r * 0.86, z0 * r * 0.86], [x, y1 * r * 0.86, z1 * r * 0.86], [x, y1 * r * 0.78, z1 * r * 0.78], [x, y0 * r * 0.78, z0 * r * 0.78], [255, 255, 255]); }
}
const re = new pc.Entity('compound'); const rm = ring.toMesh(app.graphicsDevice); re.addComponent('render', { meshInstances: [new pc.MeshInstance(rm, ringMat)], castShadows: false });
e.addChild(re); e.ringMat = ringMat;
return e;
}

let _sponsorTex = null;
function texNumber(app, n, col) {
return canvasTex(app, 128, 128, (g, W, H) => { g.clearRect(0, 0, W, H); g.font = 'bold 92px Arial Black, Arial'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.lineWidth = 10; g.strokeStyle = 'rgba(0,0,0,0.85)'; g.strokeText(String(n), W / 2, H / 2 + 4); g.fillStyle = col || '#ffffff'; g.fillText(String(n), W / 2, H / 2 + 4); }, false);
}
function addCarDecals(app, root, team) {
const tex = texNumber(app, team.num || 7, '#ffffff');
const dm = new pc.StandardMaterial(); dm.diffuseMap = tex; dm.opacityMap = tex; dm.opacityMapChannel = 'a'; dm.alphaTest = 0.35; dm.cull = pc.CULLFACE_NONE; dm.gloss = 0.7; dm.update();
const d = new MB();
d.quad([0.338, 0.5, -0.28], [0.338, 0.5, -0.86], [0.338, 0.8, -0.86], [0.338, 0.8, -0.28], [255, 255, 255], [[0, 1], [1, 1], [1, 0], [0, 0]]);
d.quad([-0.338, 0.5, -0.28], [-0.338, 0.5, -0.86], [-0.338, 0.8, -0.86], [-0.338, 0.8, -0.28], [255, 255, 255], [[1, 1], [0, 1], [0, 0], [1, 0]]);
d.quad([-0.11, 0.497, 1.74], [0.11, 0.497, 1.74], [0.11, 0.416, 2.1], [-0.11, 0.416, 2.1], [255, 255, 255], [[1, 1], [0, 1], [0, 0], [1, 0]]);
const de = new pc.Entity('decals'); de.addComponent('render', { meshInstances: [new pc.MeshInstance(d.toMesh(app.graphicsDevice, true), dm)], castShadows: false }); root.addChild(de);
if (!_sponsorTex) _sponsorTex = texSponsors(app);
const sp = (team.num || 0) % SPONSORS.length; const v0 = sp / SPONSORS.length, v1 = (sp + 1) / SPONSORS.length;
const sm = new pc.StandardMaterial(); sm.diffuseMap = _sponsorTex; sm.gloss = 0.6; sm.cull = pc.CULLFACE_NONE; sm.update();
const ds = new MB();
ds.quad([0.838, 0.22, 0.3], [0.838, 0.22, -0.4], [0.838, 0.4, -0.4], [0.838, 0.4, 0.3], [255, 255, 255], [[0, v1], [1, v1], [1, v0], [0, v0]]);
ds.quad([-0.838, 0.22, 0.3], [-0.838, 0.22, -0.4], [-0.838, 0.4, -0.4], [-0.838, 0.4, 0.3], [255, 255, 255], [[1, v1], [0, v1], [0, v0], [1, v0]]);
// rear wing endplate sponsor
ds.quad([0.497, 0.62, -2.08], [0.497, 0.62, -2.56], [0.497, 0.86, -2.56], [0.497, 0.86, -2.08], [255, 255, 255], [[0, v1], [1, v1], [1, v0], [0, v0]]);
ds.quad([-0.497, 0.62, -2.08], [-0.497, 0.62, -2.56], [-0.497, 0.86, -2.56], [-0.497, 0.86, -2.08], [255, 255, 255], [[1, v1], [0, v1], [0, v0], [1, v0]]);
const se = new pc.Entity('sponsors'); se.addComponent('render', { meshInstances: [new pc.MeshInstance(ds.toMesh(app.graphicsDevice, true), sm)], castShadows: false }); root.addChild(se);
return se;
}
function buildCarModel(app, team, opts) {
opts = opts || {};
const c1 = hexToRgb(team.c1), c2 = hexToRgb(team.c2), c3 = hexToRgb(team.c3 || '#ffffff'), cb = [20, 20, 23], cd = [45, 46, 50];
const mb = new MB();
// floor + plank + diffuser
mb.loft([{ z: 1.05, w: 0.3, y0: 0.04, y1: 0.07, ch: 0.5 }, { z: 0.8, w: 0.72, y0: 0.04, y1: 0.07, ch: 0.3 }, { z: -1.4, w: 0.76, y0: 0.04, y1: 0.07, ch: 0.3 }, { z: -1.9, w: 0.6, y0: 0.04, y1: 0.08, ch: 0.3 }], cb);
mb.box(0, 0.035, -0.1, 0.3, 0.02, 3.3, [120, 90, 60]);
mb.hexa([[-0.55, 0.06, -1.9], [0.55, 0.06, -1.9], [0.55, 0.06, -2.35], [-0.55, 0.06, -2.35], [-0.55, 0.1, -1.9], [0.55, 0.1, -1.9], [0.55, 0.32, -2.35], [-0.55, 0.32, -2.35]], cb);
// nose + monocoque
mb.loft([{ z: 2.78, w: 0.08, y0: 0.15, y1: 0.24, ch: 0.45 }, { z: 2.35, w: 0.12, y0: 0.17, y1: 0.34 }, { z: 1.8, w: 0.18, y0: 0.19, y1: 0.47 }, { z: 1.25, w: 0.26, y0: 0.17, y1: 0.57 }, { z: 0.65, w: 0.35, y0: 0.13, y1: 0.62 }, { z: -0.2, w: 0.37, y0: 0.11, y1: 0.63 }], c1);
// nose tip accent + number panel
mb.loft([{ z: 2.8, w: 0.081, y0: 0.149, y1: 0.245, ch: 0.45 }, { z: 2.55, w: 0.101, y0: 0.159, y1: 0.295 }], c2, 0, false);
// engine cover
mb.loft([{ z: -0.15, w: 0.29, y0: 0.11, y1: 0.98, ch: 0.45 }, { z: -0.6, w: 0.31, y0: 0.11, y1: 0.9 }, { z: -1.2, w: 0.25, y0: 0.11, y1: 0.7 }, { z: -1.8, w: 0.13, y0: 0.14, y1: 0.48 }, { z: -2.2, w: 0.07, y0: 0.2, y1: 0.38 }], c1);
// engine cover stripe
mb.loft([{ z: -0.16, w: 0.08, y0: 0.9, y1: 0.99, ch: 0.2 }, { z: -1.25, w: 0.06, y0: 0.62, y1: 0.715 }], c2);
// airbox intake + T-cam
mb.loft([{ z: 0.05, w: 0.12, y0: 0.82, y1: 1.02, ch: 0.35 }, { z: -0.2, w: 0.13, y0: 0.8, y1: 1.0 }], cb, 0, cb);
mb.box(0, 1.06, -0.12, 0.16, 0.06, 0.12, team.driver === 'YOU' ? [255, 210, 0] : [20, 20, 20]);
// shark fin
mb.hexa([[-0.01, 0.8, -0.35], [0.01, 0.8, -0.35], [0.01, 0.48, -1.75], [-0.01, 0.48, -1.75], [-0.01, 0.97, -0.35], [0.01, 0.97, -0.35], [0.01, 0.62, -1.75], [-0.01, 0.62, -1.75]], c1);
// sidepods
for (const s of [1, -1]) {
mb.loft([{ z: 0.78, w: 0.19, y0: 0.12, y1: 0.54, ch: 0.3 }, { z: 0.35, w: 0.26, y0: 0.11, y1: 0.6 }, { z: -0.45, w: 0.24, y0: 0.11, y1: 0.52 }, { z: -1.15, w: 0.14, y0: 0.11, y1: 0.36 }, { z: -1.6, w: 0.07, y0: 0.13, y1: 0.24 }], c1, s * 0.56, cb);
mb.loft([{ z: 0.36, w: 0.2, y0: 0.58, y1: 0.605, ch: 0.1 }, { z: -0.6, w: 0.17, y0: 0.47, y1: 0.495 }], c2, s * 0.58, false);
// bargeboard / floor edge
mb.box(s * 0.74, 0.12, 0.3, 0.02, 0.14, 1.6, cb);
// mirrors
mb.tube([s * 0.33, 0.6, 0.6], [s * 0.5, 0.68, 0.62], 0.012, cb);
mb.box(s * 0.53, 0.7, 0.62, 0.14, 0.06, 0.04, c1);
}
// cockpit surround + headrest
mb.box(0, 0.64, 0.6, 0.5, 0.03, 0.75, cb);
mb.box(0, 0.68, 0.05, 0.56, 0.12, 0.18, c1);
// driver
mb.sphere(0, 0.74, 0.22, 0.135, opts.helmet || c3, 22); if (opts.helmet2) mb.box(0, 0.815, 0.22, 0.05, 0.05, 0.27, opts.helmet2);
mb.box(0, 0.76, 0.33, 0.2, 0.06, 0.06, [10, 10, 12]);
mb.box(0, 0.66, 0.32, 0.3, 0.06, 0.1, [30, 30, 30]); // steering wheel
// halo (titanium tubes)
const hp = [[0, 0.62, 0.95], [0, 0.85, 0.7]]; mb.tube(hp[0], hp[1], 0.035, cd);
const ring = []; for (let k = 0; k <= 10; k++) { const a = -Math.PI / 2 + k / 10 * Math.PI; ring.push([Math.sin(a) * 0.3, 0.85 - (1 - Math.cos(a)) * 0.04, 0.7 - Math.cos(a) * 0.0 - (Math.sin(a) ** 2) * 0.0 - (1 - Math.cos(a)) * 0.0]); }
const hr = [[0.26, 0.84, 0.68], [0.32, 0.83, 0.45], [0.32, 0.8, 0.2], [0.3, 0.72, -0.02], [0.28, 0.66, -0.12]];
mb.tube([0, 0.85, 0.7], hr[0], 0.03, cd); mb.tube([0, 0.85, 0.7], [-hr[0][0], hr[0][1], hr[0][2]], 0.03, cd);
for (let k = 0; k < hr.length - 1; k++) { mb.tube(hr[k], hr[k + 1], 0.03, cd); mb.tube([-hr[k][0], hr[k][1], hr[k][2]], [-hr[k + 1][0], hr[k + 1][1], hr[k + 1][2]], 0.03, cd); }
// ---- extra bodywork detail ----
for (const s of [1, -1]) {
// sidepod inlet (dark recess) + cooling louvres
mb.loft([{ z: 0.795, w: 0.15, y0: 0.2, y1: 0.5, ch: 0.45 }, { z: 0.7, w: 0.14, y0: 0.22, y1: 0.48 }], [8, 8, 10], s * 0.57, [4, 4, 5]);
for (let k = 0; k < 6; k++) mb.box(s * 0.52, 0.535 - k * 0.012, -0.2 - k * 0.09, 0.2, 0.012, 0.035, [12, 12, 14]);
// floor edge scroll + fences + vanes
mb.tube([s * 0.76, 0.075, 0.95], [s * 0.76, 0.075, -1.65], 0.022, cb);
for (let k = 0; k < 4; k++) mb.box(s * (0.45 + k * 0.07), 0.08, 1.0 - k * 0.04, 0.008, 0.07, 0.35, cb);
mb.box(s * 0.7, 0.24, 0.85, 0.008, 0.2, 0.35, cb); mb.box(s * 0.66, 0.3, 0.75, 0.008, 0.12, 0.25, c2);
// mirror housing + glass
mb.loft([{ z: 0.66, w: 0.075, y0: 0.66, y1: 0.73, ch: 0.45 }, { z: 0.6, w: 0.08, y0: 0.66, y1: 0.735 }, { z: 0.58, w: 0.075, y0: 0.665, y1: 0.73 }], c1, s * 0.53, [40, 50, 60]);
// brake ducts / drums behind each wheel
for (const W of WHEELS) if (Math.sign(W.x) === s) mb.cylX(W.x - s * (W.w * 0.5 + 0.05), W.r, W.z, W.r * 0.6, 0.1, 20, cb, [70, 72, 78]);
}
// diffuser strakes + rear crash structure
for (let k = -2; k <= 2; k++) mb.box(k * 0.2, 0.19, -2.15, 0.008, 0.2, 0.4, cb);
mb.loft([{ z: -2.1, w: 0.07, y0: 0.3, y1: 0.45, ch: 0.4 }, { z: -2.38, w: 0.05, y0: 0.33, y1: 0.43 }], cb);
// nose pylons, antennas, camera pods
for (const s of [1, -1]) mb.box(s * 0.05, 0.16, 2.42, 0.012, 0.1, 0.22, cb);
mb.tube([0, 0.47, 1.65], [0, 0.6, 1.6], 0.006, cb); mb.tube([0.12, 0.62, 0.95], [0.12, 0.74, 0.9], 0.005, cb); mb.tube([0, 0.98, -0.42], [0, 1.12, -0.48], 0.005, cb);
for (const s of [1, -1]) mb.loft([{ z: 2.0, w: 0.025, y0: 0.42, y1: 0.47, ch: 0.5 }, { z: 1.9, w: 0.025, y0: 0.42, y1: 0.47 }], cb, s * 0.21, cb);
// steering wheel grips + HANS
for (const s of [1, -1]) mb.tube([s * 0.13, 0.62, 0.34], [s * 0.15, 0.72, 0.32], 0.022, [25, 25, 28]);
mb.box(0, 0.66, 0.15, 0.3, 0.06, 0.12, [30, 30, 32]);
// front wing: main plane + three flaps with curled tips, endplates, footplates (breakable)
const mbFW = new MB();
mbFW.wing(-0.92, 0.92, 2.92, 0.085, 0.3, 0.022, 0.05, cb, { curl: 0.02, segs: 14 });
mbFW.wing(-0.9, 0.9, 2.74, 0.115, 0.17, 0.016, 0.28, c2, { curl: 0.06, sweep: -0.05, segs: 14 });
mbFW.wing(-0.88, 0.88, 2.64, 0.15, 0.14, 0.014, 0.42, c1, { curl: 0.1, sweep: -0.08, segs: 14 });
mbFW.wing(-0.86, 0.86, 2.56, 0.19, 0.12, 0.012, 0.55, c2, { curl: 0.12, sweep: -0.1, segs: 14 });
for (const s of [1, -1]) { mbFW.box(s * 0.95, 0.17, 2.72, 0.02, 0.22, 0.56, c1); mbFW.box(s * 0.9, 0.075, 2.72, 0.12, 0.012, 0.5, cb); mbFW.box(s * 0.95, 0.29, 2.66, 0.022, 0.03, 0.4, c2); }
// suspension: wishbones, push rods, track rods (smooth tubes)
for (const W of WHEELS) {
const sx = Math.sign(W.x); const wx = W.x - sx * W.w * 0.45; const bz = W.front ? 1.55 : -1.45;
mb.tube([sx * 0.22, 0.42, bz + 0.25], [wx, 0.46, W.z], 0.016, cb); mb.tube([sx * 0.22, 0.42, bz - 0.25], [wx, 0.46, W.z], 0.016, cb);
mb.tube([sx * 0.2, 0.2, bz + 0.3], [wx, 0.24, W.z], 0.016, cb); mb.tube([sx * 0.2, 0.2, bz - 0.3], [wx, 0.24, W.z], 0.016, cb);
mb.tube([sx * 0.2, 0.3, bz], [wx, 0.33, W.z + (W.front ? -0.12 : 0.12)], 0.013, cb);
mb.tube([sx * 0.18, W.front ? 0.5 : 0.18, bz + 0.05], [wx, W.front ? 0.24 : 0.46, W.z], 0.013, [60, 62, 68]);
mb.box(wx + sx * 0.02, W.r, W.z, 0.05, 0.24, 0.12, [55, 57, 62]);
}
// rear wing: endplates with louvres, main plane, beam wing, swan-neck pylons
const mbRW = new MB();
for (const s of [1, -1]) {
mbRW.loft([{ z: -2.02, w: 0.014, y0: 0.42, y1: 0.98, ch: 0.5 }, { z: -2.25, w: 0.016, y0: 0.4, y1: 1.02 }, { z: -2.55, w: 0.014, y0: 0.5, y1: 1.0 }], c1, s * 0.48, c1);
for (let k = 0; k < 5; k++) mbRW.box(s * 0.497, 0.62 + k * 0.05, -2.45, 0.004, 0.012, 0.12, [10, 10, 12]);
mbRW.box(s * 0.481, 0.99, -2.28, 0.034, 0.03, 0.5, c2);
}
mbRW.wing(-0.47, 0.47, -2.06, 0.79, 0.3, 0.035, 0.18, cb, { segs: 10 });
mbRW.wing(-0.4, 0.4, -2.0, 0.43, 0.2, 0.024, 0.25, cb, { segs: 8 });
mbRW.wing(-0.35, 0.35, -2.13, 0.5, 0.16, 0.02, 0.35, cb, { segs: 8 });
for (const s of [1, -1]) mbRW.box(s * 0.06, 0.66, -2.18, 0.014, 0.42, 0.12, cb);
mb.box(0, 0.42, -2.3, 0.12, 0.08, 0.04, [80, 0, 0]);
// build body
mb.smoothNormals(40); mbFW.smoothNormals(35); mbRW.smoothNormals(35);
const matOpts = { gloss: 0.74, metal: 0.08, clearCoat: true };
if (opts.opacity) matOpts.opacity = opts.opacity;
const mat = makeMaterial(matOpts);
const root = new pc.Entity('F1 Car');
root.addChild(meshEntity(app, 'body', mb, mat, { castShadows: !opts.opacity }));
const fw = meshEntity(app, 'Front Wing', mbFW, mat, { castShadows: !opts.opacity }); root.addChild(fw); root.frontWing = fw;
const rw = meshEntity(app, 'Rear Wing', mbRW, mat, { castShadows: !opts.opacity }); root.addChild(rw); root.rearWing = rw;
// DRS flap
const fm = new MB(); fm.wing(-0.46, 0.46, 0.0, 0.0, 0.22, 0.02, 0.45, c2, { segs: 8 });
const flap = new pc.Entity('DRS Flap'); flap.setLocalPosition(0, 0.9, -2.18);
flap.addChild(meshEntity(app, 'flapMesh', fm, mat, { castShadows: false }));
rw.addChild(flap); root.flap = flap;
if (!opts.opacity) { const se = addCarDecals(app, root, team); }
// rain light
const rl = new pc.Entity('rain light'); const rlm = new pc.StandardMaterial(); rlm.diffuse = new pc.Color(0.2, 0, 0); rlm.emissive = new pc.Color(0.6, 0, 0); rlm.update();
rl.addComponent('render', { type: 'box', material: rlm, castShadows: false }); rl.setLocalScale(0.1, 0.06, 0.03); rl.setLocalPosition(0, 0.42, -2.33); root.addChild(rl); root.rainLight = rlm;
// wheels for non-physics cars (AI / ghost)
root.wheels = [];
if (opts.wheels) {
for (const W of WHEELS) {
const pivot = new pc.Entity('wheelPivot'); pivot.setLocalPosition(W.x, W.r, W.z);
const wh = opts.opacity ? null : buildWheel(app, W.r, W.w, team, W.x > 0);
if (wh) { pivot.addChild(wh); pivot.spin = wh; } else {
const gm = new MB(); gm.cylX(0, 0, 0, W.r, W.w, 12, [30, 30, 30], [30, 30, 30]); const ge = meshEntity(app, 'gw', gm, mat); pivot.addChild(ge); pivot.spin = ge;
}
pivot.front = W.front; root.addChild(pivot); root.wheels.push(pivot);
}
}
return root;
}

// =====================================================================
//  DEBRIS (broken-off parts become real physics objects)
// =====================================================================
const _dm = new pc.Mat4(), _dm2 = new pc.Mat4();
function spawnDebris(game, src, vel, o) {
o = o || {};
const e = new pc.Entity('debris');
const wt = src.getWorldTransform();
e.setPosition(src.getPosition()); e.setRotation(src.getRotation());
_dm.copy(wt).invert();
let aabb = null;
for (const r of src.findComponents('render')) {
if (!r.entity.enabled && r.entity !== src) continue;
const local = _dm2.copy(_dm).mul(r.entity.getWorldTransform());
const c = new pc.Entity('piece'); const p = new pc.Vec3(), q = new pc.Quat(), s = new pc.Vec3();
local.getTranslation(p); q.setFromMat4(local); local.getScale(s);
c.setLocalPosition(p); c.setLocalRotation(q); c.setLocalScale(s);
c.addComponent('render', { meshInstances: r.meshInstances.map(mi => new pc.MeshInstance(mi.mesh, mi.material)), castShadows: true });
e.addChild(c);
for (const mi of r.meshInstances) { const ab = mi.mesh.aabb; const lo = new pc.Vec3().copy(ab.center).mul(s).add(p); const he = new pc.Vec3().copy(ab.halfExtents).mul(s); if (!aabb) aabb = { c: lo, h: he }; else { const mn = new pc.Vec3(Math.min(aabb.c.x - aabb.h.x, lo.x - he.x), Math.min(aabb.c.y - aabb.h.y, lo.y - he.y), Math.min(aabb.c.z - aabb.h.z, lo.z - he.z)); const mx = new pc.Vec3(Math.max(aabb.c.x + aabb.h.x, lo.x + he.x), Math.max(aabb.c.y + aabb.h.y, lo.y + he.y), Math.max(aabb.c.z + aabb.h.z, lo.z + he.z)); aabb = { c: mn.clone().add(mx).mulScalar(0.5), h: mx.clone().sub(mn).mulScalar(0.5) }; } }
}
if (o.cyl) e.addComponent('collision', { type: 'cylinder', axis: 0, radius: o.cyl.r, height: o.cyl.w });
else { const h = aabb ? aabb.h : new pc.Vec3(0.2, 0.05, 0.2); e.addComponent('collision', { type: 'box', halfExtents: new pc.Vec3(Math.max(0.04, h.x), Math.max(0.03, h.y), Math.max(0.04, h.z)), linearOffset: aabb ? aabb.c : pc.Vec3.ZERO }); }
e.addComponent('rigidbody', { type: 'dynamic', mass: o.mass || 8, friction: o.cyl ? 0.9 : 0.6, restitution: 0.3, linearDamping: 0.05, angularDamping: o.cyl ? 0.05 : 0.25 });
game.app.root.addChild(e);
e.translate(0, o.lift == null ? 0.25 : o.lift, 0);
e.rigidbody.teleport(e.getPosition(), e.getRotation());
const R = () => (Math.random() - 0.5);
const v = new pc.Vec3(vel.x * (o.keep || 0.75) + R() * 6, Math.abs(vel.length()) * 0.06 + 2 + Math.random() * 4, vel.z * (o.keep || 0.75) + R() * 6);
e.rigidbody.linearVelocity = v;
e.rigidbody.angularVelocity = o.cyl ? new pc.Vec3(vel.length() / o.cyl.r * (0.5 + Math.random() * 0.5), R() * 4, R() * 4) : new pc.Vec3(R() * 18, R() * 18, R() * 18);
game.debris.push({ e, t: game.time });
while (game.debris.length > 60) { const d = game.debris.shift(); d.e.destroy(); }
return e;
}
let _chunkMeshes = null;
function spawnChunks(game, pos, vel, team, n) {
if (!_chunkMeshes) {
_chunkMeshes = [];
for (let k = 0; k < 4; k++) { const mb = new MB(); mb.box(0, 0, 0, 0.15 + Math.random() * 0.35, 0.02 + Math.random() * 0.03, 0.1 + Math.random() * 0.3, [255, 255, 255]); const cm = mb.toMesh(game.app.graphicsDevice); cm.incRefCount(); _chunkMeshes.push(cm); }
}
const cols = [[20, 20, 22], [28, 28, 30], hexToRgb(team.c1), [20, 20, 22], [34, 34, 36], hexToRgb(team.c2)]; // carbon fibre: most of the debris is black
for (let k = 0; k < n; k++) {
const src = new pc.Entity('chunk'); const col = cols[k % 6]; const m = new pc.StandardMaterial(); m.diffuse = new pc.Color(col[0] / 255, col[1] / 255, col[2] / 255); m.gloss = 0.6; m.cull = pc.CULLFACE_NONE; m.update();
src.addComponent('render', { meshInstances: [new pc.MeshInstance(_chunkMeshes[k % 4], m)] });
src.setPosition(pos.x + (Math.random() - 0.5) * 2, pos.y + 0.4 + Math.random() * 0.4, pos.z + (Math.random() - 0.5) * 2);
src.setEulerAngles(Math.random() * 360, Math.random() * 360, 0); game.app.root.addChild(src);
spawnDebris(game, src, vel, { mass: 1.5, lift: 0, keep: 0.6 }); src.destroy();
}
}


// =====================================================================
//  PEOPLE, PIT CREW, HELICOPTER
// =====================================================================
// low-poly person added into a mesh builder. pose: 'stand' | 'kneel' | 'wave'
function addPerson(mb, x, y, z, ry, shirt, pants, helmet, pose, opts) {
opts = opts || {}; const hi = opts.lod !== 'lo'; const sg = hi ? 12 : 7;
const cs = Math.cos(ry), sn = Math.sin(ry);
const T = (lx, ly, lz) => [x + lx * cs + lz * sn, y + ly, z - lx * sn + lz * cs];
const tb = (p, q, r, col, r2) => mb.tube(T(p[0], p[1], p[2]), T(q[0], q[1], q[2]), r, col, sg, r2);
const sp = (p, r, col, sy) => { const c = T(p[0], p[1], p[2]); mb.sphere(c[0], c[1], c[2], r, col, hi ? 12 : 8, sy); };
// elliptical tapered ring section (torso) between heights y0..y1
const ell = (y0, y1, rx0, rz0, rx1, rz1, col, dz) => {
dz = dz || 0; const n = hi ? 14 : 8; const base = mb.count;
for (let k = 0; k <= n; k++) { const an = k / n * Math.PI * 2, c = Math.cos(an), s2 = Math.sin(an); const nx = c * cs + s2 * sn, nz = -c * sn + s2 * cs;
const p0 = T(c * rx0, y0, s2 * rz0 + dz), p1 = T(c * rx1, y1, s2 * rz1 + dz); mb._v(p0[0], p0[1], p0[2], nx, 0, nz, col, 0, 0); mb._v(p1[0], p1[1], p1[2], nx, 0, nz, col, 0, 1); }
for (let k = 0; k < n; k++) { const i0 = base + k * 2; mb.i.push(i0, i0 + 2, i0 + 1, i0 + 1, i0 + 2, i0 + 3); }
const cap = T(0, y1, dz); const ci = mb.count; mb._v(cap[0], cap[1], cap[2], 0, 1, 0, col, 0, 0); for (let k = 0; k < n; k++) mb.i.push(ci, base + k * 2 + 1, base + k * 2 + 3);
};
const kneel = pose === 'kneel', carry = pose === 'carry', wave = pose === 'wave';
const skin = opts.skin || [205, 160, 125], shoe = opts.shoe || [28, 28, 30], glove = opts.glove || (helmet ? [30, 30, 32] : skin), stripe = opts.stripe;
const k = kneel ? 0.46 : 0;
// legs + shoes
for (const sx of [-1, 1]) {
const hx = sx * 0.095;
if (kneel) { const knee = [hx, 0.08, 0.12], ank = [hx, 0.08, -0.32]; tb([hx, 0.56, 0.02], knee, 0.082, pants, 0.064); sp(knee, 0.066, pants); tb(knee, ank, 0.062, pants, 0.05); const c = T(hx, 0.06, -0.38); mb.box(c[0], c[1], c[2], 0.1, 0.09, 0.2, shoe, ry); }
else { const knee = [hx, 0.5, 0.02], ank = [hx * 0.95, 0.1, 0]; tb([hx, 0.94, 0], knee, 0.085, pants, 0.065); sp(knee, 0.066, pants); tb(knee, ank, 0.062, pants, 0.048); const c = T(hx * 0.95, 0.045, 0.05); mb.box(c[0], c[1], c[2], 0.105, 0.09, 0.26, shoe, ry); if (stripe) tb([hx, 0.3, 0], [hx, 0.34, 0], 0.066, stripe); }
}
// pelvis, torso, shoulders, neck, head
ell(0.86 - k, 1.0 - k, 0.17, 0.11, 0.165, 0.11, pants);
ell(0.98 - k, 1.22 - k, 0.16, 0.105, 0.19, 0.115, shirt);
ell(1.2 - k, 1.44 - k, 0.19, 0.115, 0.16, 0.1, shirt);
if (stripe) ell(1.12 - k, 1.16 - k, 0.18, 0.112, 0.182, 0.113, stripe);
for (const sx of [-1, 1]) sp([sx * 0.19, 1.4 - k, 0], 0.07, shirt);
tb([0, 1.42 - k, 0], [0, 1.52 - k, 0.01], 0.05, helmet ? [40, 40, 44] : skin);
// arms
for (const sx of [-1, 1]) {
const sh = [sx * 0.205, 1.39 - k, 0]; let el, wr;
if (wave && sx < 0) { el = [sx * 0.33, 1.62 - k, 0.02]; wr = [sx * 0.36, 1.88 - k, 0.05]; }
else if (kneel) { el = [sx * 0.24, 1.15 - k, 0.22]; wr = [sx * 0.12, 1.05 - k, 0.42]; }
else if (carry) { el = [sx * 0.24, 1.16, 0.2]; wr = [sx * 0.18, 1.12, 0.42]; }
else { el = [sx * 0.24, 1.12 - k, 0.04]; wr = [sx * 0.25, 0.86 - k, 0.08]; }
tb(sh, el, 0.058, shirt, 0.05); sp(el, 0.05, shirt); tb(el, wr, 0.048, helmet ? shirt : skin, 0.04); sp(wr, 0.048, glove);
if (stripe && hi) tb([sh[0] + (el[0] - sh[0]) * 0.55, sh[1] + (el[1] - sh[1]) * 0.55, sh[2] + (el[2] - sh[2]) * 0.55], [sh[0] + (el[0] - sh[0]) * 0.65, sh[1] + (el[1] - sh[1]) * 0.65, sh[2] + (el[2] - sh[2]) * 0.65], 0.056, stripe);
}
const hy = 1.62 - k;
if (helmet) { sp([0, hy + 0.01, 0], 0.135, helmet, 1.05); const v = T(0, hy + 0.01, 0.1); mb.box(v[0], v[1], v[2], 0.19, 0.07, 0.07, [18, 20, 26], ry); const c = T(0, hy - 0.08, 0.09); mb.box(c[0], c[1], c[2], 0.15, 0.05, 0.06, helmet, ry); }
else { sp([0, hy, 0], 0.105, skin, 1.15); sp([0, hy + 0.035, -0.018], 0.108, opts.hair || [50, 36, 24], 1.0); if (opts.cap) { const c = T(0, hy + 0.1, 0.06); mb.box(c[0], c[1], c[2], 0.2, 0.03, 0.18, opts.cap, ry); } }
}
function personEntity(app, shirt, pants, helmet, pose, opts) {
const mb = new MB(); addPerson(mb, 0, 0, 0, 0, shirt, pants, helmet, pose, Object.assign({ lod: 'hi' }, opts || {}));
return meshEntity(app, 'person', mb, makeMaterial({ gloss: 0.3 }), { castShadows: true });
}
const SHIRTS = [[220, 30, 30], [30, 60, 200], [240, 240, 240], [255, 140, 0], [20, 140, 60], [250, 210, 0], [140, 40, 160], [30, 30, 30], [0, 160, 200], [230, 100, 160]];

// static crowds, marshals and other teams' crews (one merged mesh)
function addTrackPeople(app, td, root) {
const mb = new MB(); const r = mulberry32(77); const hw = td.hw, N = td.N, wo = td.wallOff;
// fans behind the fences at slow corners
for (const c of td.cornersRaw) {
if (c.radius > 160) continue; const s = c.dir === 'L' ? 1 : 0; const sign = s === 0 ? 1 : -1;
for (let k = 0; k < 24; k++) {
const i = td.idx(c.start - 10 + Math.floor(r() * (td.fwd(c.start, c.end) + 30))); const off = sign * (wo[s][i] + 2.2 + r() * 6);
const p = td.pointAt(i, off); const face = Math.atan2(-td.n[i][0] * sign, -td.n[i][1] * sign); if (!trackClear(td, p[0], p[1], i, 2)) continue;
addPerson(mb, p[0], 0, p[1], face, SHIRTS[Math.floor(r() * SHIRTS.length)], [40 + r() * 40, 40 + r() * 40, 70 + r() * 60], null, r() < 0.25 ? 'wave' : 'stand', { lod: 'lo', skin: [[244, 214, 190], [228, 186, 150], [198, 150, 110], [150, 104, 70], [102, 68, 46]][Math.floor(r() * 5)], hair: [[30, 24, 20], [90, 60, 30], [200, 170, 110], [60, 40, 25], [20, 20, 20]][Math.floor(r() * 5)], cap: r() < 0.35 ? SHIRTS[Math.floor(r() * SHIRTS.length)] : null });
}
}
// marshals next to the posts
for (let i = 0; i < N; i += Math.round(380 / td.ds)) {
const s = (i / Math.round(380 / td.ds)) % 2 ? 0 : 1; const sign = s === 0 ? 1 : -1;
{ const j0 = i; const ph = td.pointAt(j0, sign * (wo[s][j0] + 3.6)); if (!trackClear(td, ph[0], ph[1], j0, 3)) continue; const yawh = Math.atan2(td.t[j0][0], td.t[j0][1]); mb.box(ph[0], 1.25, ph[1], 2.2, 2.5, 2.4, [240, 240, 240], yawh); mb.box(ph[0], 2.6, ph[1], 2.6, 0.18, 2.8, [226, 98, 43], yawh); mb.box(ph[0], 1.6, ph[1], 2.25, 0.8, 1.6, [40, 60, 80], yawh); mb.tube([ph[0], 2.7, ph[1]], [ph[0], 5.2, ph[1]], 0.04, [200, 200, 200]); mb.box(ph[0] + td.t[j0][0] * 0.45, 4.9, ph[1] + td.t[j0][1] * 0.45, 0.02, 0.5, 0.8, [20, 160, 60], yawh); }
for (const dz of [-2.2, 2.4]) { const j = td.idx(i + Math.round(dz / td.ds)); const p = td.pointAt(j, sign * (wo[s][j] + 1.4)); const face = Math.atan2(-td.n[j][0] * sign, -td.n[j][1] * sign); addPerson(mb, p[0], 0, p[1], face, [250, 120, 10], [250, 120, 10], null, 'stand', { lod: 'lo', stripe: [230, 230, 230], cap: [250, 120, 10] }); }
}
// crews in front of the other garages
const gOff = td.pitSide * (Math.abs(td.pitOff) + td.pitHalf + 0.8);
for (let k = -4; k <= 4; k++) {
if (k === 0) continue; const i = td.idx(td.pitBox + k * 6); const team = TEAMS[(Math.abs(k) + (k < 0 ? 4 : 0)) % TEAMS.length]; const col = hexToRgb(team.c1);
for (let m = 0; m < 4; m++) { const j = td.idx(i + m - 2); const p = td.pointAt(j, gOff - td.pitSide * (0.3 + r() * 1.2)); const face = Math.atan2(-td.n[j][0] * td.pitSide, -td.n[j][1] * td.pitSide); addPerson(mb, p[0], 0, p[1], face + (r() - 0.5), col, col, col, 'stand', { lod: 'lo', stripe: [235, 235, 235] }); }
}
root.addChild(meshEntity(app, 'People', mb, makeMaterial({ gloss: 0.3 }), { castShadows: false }));
}

// animated pit crew + equipment for the player's box
class PitCrew {
constructor(game) {
const app = this.app = game.app, td = game.td; this.g = game;
const team = game.playerTeam || TEAMS[0], c1 = hexToRgb(team.c1), c2 = hexToRgb(team.c2);
this.root = new pc.Entity('Pit Crew'); app.root.addChild(this.root);
const i = td.pitBox; const p = td.pointAt(i, td.pitLat[i]); const t = td.t[i];
this.root.setPosition(p[0], hAt(p[0], p[1]), p[1]); this.root.setEulerAngles(0, Math.atan2(t[0], t[1]) * 180 / Math.PI, 0);
const out = td.pitSide; // garage side (car-local x sign = left)
this.out = out;
this.crew = [];
const add = (role, x, z, ry, pose, opts) => { const e = personEntity(app, c1, c1, c1, pose, { stripe: c2, glove: [25, 25, 28] }); e.setLocalPosition(x, 0, z); e.setLocalEulerAngles(0, ry, 0); this.root.addChild(e); const m = { e, role, home: new pc.Vec3(x, 0, z), ready: new pc.Vec3(x, 0, z), opts: opts || {} }; this.crew.push(m); return m; };
// wheel crews (gunner kneels at the wheel, tyre-off and tyre-on men)
this.tyres = [];
for (const W of WHEELS) {
const sx = Math.sign(W.x);
const gun = add('gun', W.x + sx * 0.75, W.z, sx > 0 ? -90 : 90, 'kneel'); gun.ready.set(W.x + sx * 0.6, 0, W.z); gun.home.set(W.x + sx * 1.6, 0, W.z);
const off = add('off', W.x + sx * 1.0, W.z + 0.7 * Math.sign(W.z), sx > 0 ? -90 : 90, 'carry'); off.home.set(W.x + sx * 2.0, 0, W.z + 0.9 * Math.sign(W.z));
const on = add('on', W.x + sx * 1.0, W.z - 0.7 * Math.sign(W.z), sx > 0 ? -90 : 90, 'carry'); on.home.set(W.x + sx * 2.0, 0, W.z - 0.9 * Math.sign(W.z));
// tyre carried by the "on" man (new) and an old one that appears when removed
const nt = buildWheel(app, W.r, W.w, team, sx > 0); nt.setLocalPosition(0, 1.02, 0.52); nt.setLocalEulerAngles(0, 90, 0); on.e.addChild(nt); this.tyres.push(nt);
const ot = buildWheel(app, W.r, W.w, team, sx > 0); ot.setLocalPosition(0, 1.02, 0.52); ot.setLocalEulerAngles(0, 90, 0); ot.enabled = false; off.e.addChild(ot); off.oldTyre = ot; on.newTyre = nt;
// wheel gun
const gmb = new MB(); gmb.box(0, 0.55, 0.35, 0.12, 0.16, 0.34, [40, 40, 44]); gmb.box(0, 0.42, 0.28, 0.06, 0.2, 0.06, [30, 30, 30]); gmb.tube([0, 0.55, 0.15], [0, 0.05, -0.6], 0.025, [220, 200, 20]);
gun.e.addChild(meshEntity(app, 'wheelgun', gmb, makeMaterial({ gloss: 0.6, metal: 0.5 })));
}
// jacks
const jack = (z, dir) => { const m = add('jack', 0, z + dir * 1.3, dir > 0 ? 180 : 0, 'stand'); m.home.set(0, 0, z + dir * 2.4); const jm = new MB(); jm.tube([0, 0.95, 0.25], [0, 0.18, 1.15], 0.04, [60, 60, 66]); jm.box(0, 0.12, 1.2, 0.5, 0.12, 0.3, [220, 30, 30]); jm.box(-0.3, 0.06, 1.15, 0.1, 0.12, 0.12, [20, 20, 20]); jm.box(0.3, 0.06, 1.15, 0.1, 0.12, 0.12, [20, 20, 20]); m.e.addChild(meshEntity(app, 'jack', jm, makeMaterial({ gloss: 0.5, metal: 0.4 }))); return m; };
jack(3.0, 1); jack(-2.6, -1);
// wing adjusters, side stabilisers
add('stab', 1.5, 0.2, -90, 'stand'); add('stab', -1.5, 0.2, 90, 'stand');
// lollipop man
const lol = add('lolly', -out * 1.6, 3.8, 180, 'stand'); const lm = new MB(); lm.tube([0.27, 1.0, 0.1], [0.27, 2.3, 0.6], 0.02, [30, 30, 30]); lm.cylX(0.27, 2.45, 0.66, 0.32, 0.04, 16, [230, 20, 20], [230, 20, 20]);
const le = meshEntity(app, 'lollipop', lm, makeMaterial({ gloss: 0.4 })); le.setLocalEulerAngles(0, 0, 90); lol.e.addChild(le); this.lolly = le;
// tyre stacks with blankets + pit gantry light
const smb = new MB();
for (let k = 0; k < 4; k++) { const z = -3 + k * 2; for (let h = 0; h < 2; h++) smb.cylX(out * 3.4, 0.36 + h * 0.75, z, 0.36, 0.34, 14, [30, 30, 30], [60, 60, 60]); smb.box(out * 3.4, 0.36, z, 0.4, 0.76, 0.78, [200, 30, 30]); }
smb.box(out * 2.9, 2.6, 0, 0.12, 5.2, 0.12, [60, 60, 66]); smb.box(out * 1.4, 5.1, 0, 3.0, 0.12, 0.3, [60, 60, 66]);
this.root.addChild(meshEntity(app, 'equipment', smb, makeMaterial({ gloss: 0.4 })));
this.state = 'idle';
}
destroy() { this.root.destroy(); }
update(dt) {
const g = this.g, td = g.td, p = g.pit; const dBox = td.fwd(g.pIdx, td.pitBox) * td.ds; const coming = g.autoPit === 'in' && dBox < 250;
const stopped = p.state === 'stopped'; const t = stopped ? p.t : 0; const dur = p.dur || 2.4;
for (const m of this.crew) {
let tgt = (coming || stopped) ? m.ready : m.home;
const cur = m.e.getLocalPosition(); const lerpK = 1 - Math.exp(-dt * 8);
if (m.role === 'off' && stopped && t > 0.35) { tgt = m.home; }
if (m.role === 'on' && stopped && t > 0.5 && t < dur - 0.6) { tgt = new pc.Vec3(m.ready.x * 0.85, 0, m.ready.z); }
if (m.role === 'jack' && stopped && t > dur - 0.25) tgt = m.home;
m.e.setLocalPosition(lerp(cur.x, tgt.x, lerpK), 0, lerp(cur.z, tgt.z, lerpK));
if (m.oldTyre) m.oldTyre.enabled = stopped && t > 0.3;
if (m.newTyre) m.newTyre.enabled = !(stopped && t > 0.9);
}
// car wheels vanish while being swapped, body lifted by the jacks
if (stopped) { const off = t > 0.3 && t < 0.9; for (const w of g.wheelVis) w.enabled = !off; g.model.setLocalPosition(0, t > 0.1 && t < dur - 0.2 ? 0.06 : 0, 0); }
else if (this.wasStopped) { for (let k = 0; k < 4; k++) g.wheelVis[k].enabled = !g.broken.w[k]; g.model.setLocalPosition(0, 0, 0); }
this.wasStopped = stopped;
this.lolly.setLocalEulerAngles(0, 0, stopped && t > dur - 0.3 ? 0 : 90);
if (stopped && t > 0.35 && t < dur - 0.5) for (const m of this.crew) if (m.role === 'gun') m.e.setLocalPosition(m.e.getLocalPosition().x, Math.sin(t * 40) * 0.01, m.e.getLocalPosition().z);
}
}

// TV helicopter that follows the leader / player
class Helicopter {
constructor(app) {
const mb = new MB(); const body = [240, 240, 245], dark = [30, 32, 40], red = [200, 20, 30];
mb.loft([{ z: 2.2, w: 0.35, y0: 0.4, y1: 1.2, ch: 0.5 }, { z: 1.4, w: 0.85, y0: 0.0, y1: 1.9, ch: 0.45 }, { z: -0.4, w: 0.9, y0: 0.0, y1: 2.0, ch: 0.45 }, { z: -1.6, w: 0.5, y0: 0.5, y1: 1.7, ch: 0.45 }, { z: -6.2, w: 0.14, y0: 1.3, y1: 1.6, ch: 0.4 }], body);
mb.loft([{ z: 2.1, w: 0.33, y0: 0.55, y1: 1.15, ch: 0.5 }, { z: 1.45, w: 0.8, y0: 0.35, y1: 1.6, ch: 0.45 }], dark, 0, false);
mb.box(0, 1.0, 0.2, 1.84, 0.12, 1.4, red); mb.box(0, 1.65, -6.0, 0.06, 1.2, 0.7, body);
for (const s of [1, -1]) { mb.tube([s * 0.7, 0.0, 1.0], [s * 0.7, -0.45, 1.0], 0.04, dark); mb.tube([s * 0.7, 0.0, -0.8], [s * 0.7, -0.45, -0.8], 0.04, dark); mb.box(s * 0.7, -0.47, 0.1, 0.08, 0.06, 3.0, dark); }
mb.box(0, 2.15, 0, 0.3, 0.3, 0.6, dark);
this.e = meshEntity(app, 'Helicopter', mb, makeMaterial({ gloss: 0.7, metal: 0.3 }), { castShadows: true }); app.root.addChild(this.e);
const rm = new MB(); rm.box(0, 0, 0, 11, 0.04, 0.35, dark); rm.box(0, 0, 0, 0.35, 0.04, 11, dark); this.rotor = meshEntity(app, 'rotor', rm, makeMaterial({ gloss: 0.3, opacity: 0.55 })); this.rotor.setLocalPosition(0, 2.35, 0); this.e.addChild(this.rotor);
const tm = new MB(); tm.box(0, 0, 0, 0.04, 2.0, 0.25, dark); this.tail = meshEntity(app, 'tailrotor', tm, makeMaterial({ gloss: 0.3, opacity: 0.6 })); this.tail.setLocalPosition(0.12, 1.65, -6.1); this.e.addChild(this.tail);
this.pos = new pc.Vec3(0, 80, 0); this.ang = 0; this.vel = new pc.Vec3();
}
destroy() { this.e.destroy(); }
update(dt, target, fwd) {
this.ang += dt * 0.18;
const want = new pc.Vec3(target.x - fwd.x * 40 + Math.cos(this.ang) * 70, target.y + 55, target.z - fwd.z * 40 + Math.sin(this.ang) * 70);
this.pos.lerp(this.pos, want, 1 - Math.exp(-dt * 0.6));
const d = new pc.Vec3().sub2(target, this.pos); const yaw = Math.atan2(d.x, d.z) * 180 / Math.PI;
this.e.setPosition(this.pos); this.e.setEulerAngles(8, yaw, Math.sin(this.ang * 2) * 4);
this.rotor.rotateLocal(0, dt * 1600, 0); this.tail.rotateLocal(dt * 2400, 0, 0);
}
}


// =====================================================================
//  ENVIRONMENT: real-world scenery per circuit, sky, weather, time of day
// =====================================================================
const THEMES = {
lakeside: { ground: 'green', far: 'hills', city: 0, trees: 1, time: 'day', rain: 0.2 },
melbourne: { ground: 'green', far: 'flat', city: 0.55, tall: 1.9, trees: 1.3, time: 'day', rain: 0.25 },
shanghai: { ground: 'green', far: 'flat', city: 0.7, tall: 2.5, trees: 0.4, time: 'day', rain: 0.3 },
suzuka: { ground: 'green', far: 'hills', city: 0.08, trees: 1.6, time: 'day', rain: 0.35, wheel: true },
bahrain: { ground: 'sand', far: 'dunes', city: 0.05, trees: 0, palms: 0.3, time: 'night', rain: 0 },
jeddah: { ground: 'sand', far: 'flat', city: 0.45, tall: 1.5, trees: 0, palms: 0.6, sea: 'w', time: 'night', rain: 0 },
miami: { ground: 'dry', stadium: true, far: 'flat', city: 0.4, tall: 1.6, trees: 0.2, palms: 0.7, sea: 'e', time: 'day', rain: 0.2 },
montreal: { ground: 'green', far: 'flat', city: 0.5, tall: 2.1, trees: 1.4, sea: 'n', time: 'day', rain: 0.3 },
monaco: { ground: 'urban', style: 'med', cityAll: true, monaco: true, far: 'mountains', city: 1, tall: 1.4, trees: 0.15, palms: 0.35, sea: 's', yachts: true, time: 'day', rain: 0.15 },
barcelona: { ground: 'dry', far: 'hills', city: 0.08, trees: 0.6, time: 'day', rain: 0.15 },
redbullring: { ground: 'green', far: 'alps', city: 0, trees: 1.3, time: 'day', rain: 0.3 },
silverstone: { ground: 'green', wing: true, far: 'flat', city: 0, trees: 0.8, time: 'day', rain: 0.45 },
spa: { ground: 'green', far: 'forest', city: 0.02, trees: 2.3, time: 'day', rain: 0.55 },
hungaroring: { ground: 'dry', far: 'hills', city: 0.03, trees: 0.8, time: 'day', rain: 0.2 },
zandvoort: { ground: 'dune', far: 'dunes', city: 0.05, trees: 0.25, sea: 'w', time: 'day', rain: 0.35 },
monza: { ground: 'green', far: 'flat', city: 0.03, trees: 2.3, time: 'day', rain: 0.25 },
madrid: { ground: 'dry', style: 'med', far: 'flat', city: 0.6, tall: 1.3, trees: 0.3, time: 'day', rain: 0.1 },
baku: { ground: 'urban', far: 'flat', city: 0.85, tall: 1.7, trees: 0.1, palms: 0.25, sea: 'e', time: 'day', rain: 0.1, flames: true },
singapore: { ground: 'urban', mbs: true, far: 'flat', city: 1, tall: 2.6, trees: 0.5, palms: 0.4, sea: 's', time: 'night', rain: 0.3, wheel: true },
cota: { ground: 'dry', far: 'flat', city: 0.06, trees: 0.4, time: 'day', rain: 0.2, tower: true },
mexico: { ground: 'dry', stadium: true, far: 'mountains', city: 0.5, tall: 0.8, trees: 0.4, time: 'day', rain: 0.2 },
interlagos: { ground: 'green', far: 'hills', city: 0.65, tall: 1.5, trees: 0.7, time: 'day', rain: 0.45 },
lasvegas: { ground: 'urban', wheel: true, far: 'mountains', city: 1, tall: 2.3, trees: 0, palms: 0.25, time: 'night', rain: 0, neon: true, sphere: true },
lusail: { ground: 'sand', far: 'flat', city: 0.12, trees: 0, palms: 0.2, time: 'night', rain: 0 },
yasmarina: { ground: 'sand', yas: true, far: 'flat', city: 0.25, tall: 1.2, trees: 0, palms: 0.6, sea: 'n', yachts: true, time: 'dusk', rain: 0 },
random: { ground: 'green', far: 'hills', city: 0.1, trees: 1, time: 'day', rain: 0.2 },
custom: { ground: 'green', far: 'hills', city: 0.1, trees: 1, time: 'day', rain: 0.2 }
};
let CUR_THEME = THEMES.lakeside;
const GROUND_COLS = { urban: [128, 127, 122], green: [74, 122, 52], dry: [116, 128, 70], sand: [200, 172, 122], dune: [150, 152, 98] };

const SKY_PAL = {
day_sun: ['#2a68c4', '#5f9ce0', '#d3e5f3', '#4d5844'], day_cloud: ['#76869a', '#a2aebb', '#d4d9de', '#464c44'], day_rain: ['#454e58', '#646e78', '#959ea5', '#33372f'],
dusk_sun: ['#1d2b5a', '#7b5b8e', '#f4a45a', '#3e3530'], dusk_cloud: ['#2d3450', '#6b5b72', '#d08a5c', '#34302c'], dusk_rain: ['#22262f', '#40444f', '#7a6f6a', '#26282a'],
night_sun: ['#02040b', '#071020', '#1c2544', '#0b0e16'], night_cloud: ['#04060c', '#0d1220', '#262c40', '#0b0e14'], night_rain: ['#05070b', '#0e131b', '#272d37', '#0b0e12']
};

function weatherKey(W) { return W.tod + '_' + W.cond; }
function drawSky(g, w, h, W, theme) {
const P = SKY_PAL[weatherKey(W)] || SKY_PAL.day_sun; const H2 = h / 2;
let gr = g.createLinearGradient(0, 0, 0, H2); gr.addColorStop(0, P[0]); gr.addColorStop(0.55, P[1]); gr.addColorStop(1, P[2]); g.fillStyle = gr; g.fillRect(0, 0, w, H2 + 1);
gr = g.createLinearGradient(0, H2, 0, h); gr.addColorStop(0, P[2]); gr.addColorStop(0.06, P[3]); gr.addColorStop(1, P[3]); g.fillStyle = gr; g.fillRect(0, H2, w, H2);
const r = mulberry32(17 + W.cond.length * 7 + W.tod.length);
if (W.tod === 'night') { for (let i = 0; i < (W.cond === 'sun' ? 900 : 120); i++) { const y = r() * H2 * 0.8; g.fillStyle = 'rgba(255,255,255,' + (0.3 + r() * 0.7) + ')'; g.fillRect(r() * w, y, 1, 1); } }
// sun / moon
const su = 0.32 * w, el = W.tod === 'day' ? 50 : W.tod === 'dusk' ? 7 : 38; const sy = H2 - el / 90 * H2;
if (W.cond !== 'rain') {
const rad = W.tod === 'night' ? 10 : 22; const glow = W.tod === 'night' ? 60 : (W.tod === 'dusk' ? 260 : 170);
gr = g.createRadialGradient(su, sy, 0, su, sy, glow); const c0 = W.tod === 'dusk' ? '255,200,140' : W.tod === 'night' ? '200,210,255' : '255,250,235';
gr.addColorStop(0, 'rgba(' + c0 + ',' + (W.cond === 'cloud' ? 0.45 : 0.9) + ')'); gr.addColorStop(0.12, 'rgba(' + c0 + ',0.35)'); gr.addColorStop(1, 'rgba(' + c0 + ',0)'); g.fillStyle = gr; g.fillRect(su - glow, sy - glow, glow * 2, glow * 2);
g.fillStyle = 'rgba(' + c0 + ',1)'; g.beginPath(); g.arc(su, sy, rad * (W.tod === 'dusk' ? 1.4 : 1), 0, Math.PI * 2); g.fill();
}
// city glow at night
if (W.tod !== 'day' && theme.city > 0.3) { gr = g.createLinearGradient(0, H2 - 70, 0, H2 + 4); gr.addColorStop(0, 'rgba(255,150,70,0)'); gr.addColorStop(1, 'rgba(255,150,70,' + (0.18 + theme.city * 0.2) + ')'); g.fillStyle = gr; g.fillRect(0, H2 - 70, w, 74); }
// clouds: soft puffs, flattened towards the horizon
const n = W.cond === 'sun' ? 22 : W.cond === 'cloud' ? 90 : 140;
const cc = W.tod === 'night' ? [40, 46, 60] : W.tod === 'dusk' ? [250, 190, 160] : W.cond === 'rain' ? [120, 126, 134] : [255, 255, 255];
for (let i = 0; i < n; i++) {
const y = H2 - Math.pow(r(), 1.6) * H2 * 0.75; const f = (H2 - y) / H2; const cx = r() * w; const sx = (60 + r() * 140) * (0.6 + f), sy2 = sx * (0.18 + f * 0.35);
const a = (W.cond === 'sun' ? 0.55 : 0.65) * (0.6 + r() * 0.4);
for (let k = 0; k < 6; k++) {
const px = cx + (r() - 0.5) * sx, py = y + (r() - 0.5) * sy2 * 0.6, pr = sx * (0.25 + r() * 0.3);
for (const dx of [0, -w, w]) { gr = g.createRadialGradient(px + dx, py, 0, px + dx, py, pr); const shade = 1 - (r() * 0.15); gr.addColorStop(0, 'rgba(' + Math.round(cc[0] * shade) + ',' + Math.round(cc[1] * shade) + ',' + Math.round(cc[2] * shade) + ',' + a + ')'); gr.addColorStop(1, 'rgba(' + cc[0] + ',' + cc[1] + ',' + cc[2] + ',0)'); g.fillStyle = gr; g.save(); g.translate(px + dx, py); g.scale(1, sy2 / pr + 0.3); g.translate(-(px + dx), -py); g.fillRect(px + dx - pr, py - pr, pr * 2, pr * 2); g.restore(); }
}
}
if (W.cond === 'rain') { g.fillStyle = 'rgba(110,116,124,0.35)'; g.fillRect(0, 0, w, H2); }
}

const _skyCache = {};
function applyEnvironment(game, W) {
const app = game.app, theme = CUR_THEME; const key = weatherKey(W) + '|' + (theme.city > 0.3 ? 'c' : '');
try {
let e = _skyCache[key];
if (!e) {
const tex = canvasTex(app, 2048, 1024, (g, w, h) => drawSky(g, w, h, W, theme), false);
tex.projection = pc.TEXTUREPROJECTION_EQUIRECT; tex.addressU = pc.ADDRESS_REPEAT;
const cube = pc.EnvLighting.generateSkyboxCubemap(tex, 1024);
const atlas = pc.EnvLighting.generateAtlas(pc.EnvLighting.generateLightingSource(tex));
e = _skyCache[key] = { cube, atlas };
}
app.scene.envAtlas = e.atlas; app.scene.skybox = e.cube; app.scene.skyboxMip = 0;
} catch (err) { console.warn('sky', err); }
const night = W.tod === 'night', dusk = W.tod === 'dusk', rain = W.cond === 'rain', cloud = W.cond === 'cloud';
app.scene.skyboxIntensity = night ? 0.8 : rain ? 0.9 : 0.9; { let fill = app.root.findByName('NightFill'); if (!fill) { fill = new pc.Entity('NightFill'); fill.addComponent('light', { type: 'directional', castShadows: false, intensity: 0.75, color: new pc.Color(0.92, 0.94, 1) }); app.root.addChild(fill); } fill.setEulerAngles(38, 150, 0); fill.enabled = night; } // floodlights light the circuit from every side at night app.scene.exposure = night ? 1.05 : rain ? 0.95 : 1.0;
const light = app.root.findByName('Light');
if (light && light.light) {
const L = light.light;
if (night) { L.intensity = 1.25; L.color = new pc.Color(0.93, 0.95, 1.0); light.setEulerAngles(22, -20, 0); }
else if (dusk) { L.intensity = rain ? 0.5 : 1.35; L.color = new pc.Color(1.0, 0.72, 0.48); light.setEulerAngles(72, -62, 0); }
else { L.intensity = rain ? 0.75 : cloud ? 0.95 : 1.6; L.color = rain || cloud ? new pc.Color(0.9, 0.93, 0.98) : new pc.Color(1, 0.96, 0.9); light.setEulerAngles(48, -35, 0); }
L.shadowIntensity = rain ? 0.35 : cloud ? 0.6 : 1;
}
// fog / haze
const P = SKY_PAL[weatherKey(W)]; const fc = new pc.Color().fromString ? new pc.Color().fromString(P[2]) : new pc.Color(0.8, 0.85, 0.9);
const fs = rain ? 40 : night ? 400 : 900, fe = rain ? 1300 : night ? 7000 : cloud ? 7500 : 11000;
try { const fg = app.scene.fog; if (fg && typeof fg === 'object') { fg.type = pc.FOG_LINEAR; fg.color = fc; fg.start = fs; fg.end = fe; } else { app.scene.fog = pc.FOG_LINEAR; app.scene.fogColor = fc; app.scene.fogStart = fs; app.scene.fogEnd = fe; } } catch (err) { }
if (game.cameraFrame) { game.cameraFrame.bloom.intensity = night ? 0.03 : 0.01; game.cameraFrame.update(); }
// wet surfaces
const sc = game.scene && game.scene.root; game.wetness = rain ? 1 : 0;
const wetMat = (name, dark, gloss) => { const e = sc && sc.findByName(name); if (!e || !e.render) return; const m = e.render.meshInstances[0].material; if (m._dry == null) m._dry = { g: m.gloss, d: m.diffuse.clone() }; m.gloss = rain ? gloss : m._dry.g; m.diffuse = rain ? new pc.Color(dark, dark, dark * 1.03) : m._dry.d; m.update(); };
wetMat('Asphalt', 0.72, 0.8); wetMat('Curbs', 0.8, 0.7); wetMat('Grass', 0.82, 0.35); wetMat('Gravel', 0.75, 0.3);
if (game.env) { if (game.env.flood) game.env.flood.enabled = night || (dusk && rain); if (game.env.winMat) { game.env.winMat.emissive = night || dusk ? new pc.Color(1, 1, 1) : new pc.Color(0, 0, 0); game.env.winMat.update(); } if (game.env.medMat) { game.env.medMat.emissive = night || dusk ? new pc.Color(1, 1, 1) : new pc.Color(0, 0, 0); game.env.medMat.update(); } if (game.env.lmMat) { game.env.lmMat.emissiveIntensity = night ? 2.5 : dusk ? 1.6 : 1.1; game.env.lmMat.update(); } if (game.env.neonMat) { game.env.neonMat.emissiveIntensity = night ? 2.2 : dusk ? 1.4 : 0.5; game.env.neonMat.update(); } }
if (game.rain) game.rain.root.enabled = rain;
try { CITY.env(game, W); } catch (e) { console.warn('city env', e); }
}

function texFacade(app, lit) {
return canvasTex(app, 256, 256, (g, w, h) => {
const r = mulberry32(lit ? 41 : 40); const cw = w / 8, ch = h / 8;
g.fillStyle = lit ? '#000' : '#dcdde0'; g.fillRect(0, 0, w, h);
for (let y = 0; y < 8; y++) for (let x = 0; x < 8; x++) {
if (lit) { if (r() < 0.42) { const k = 0.6 + r() * 0.4; g.fillStyle = r() < 0.75 ? 'rgba(255,214,150,' + k + ')' : 'rgba(200,225,255,' + k + ')'; g.fillRect(x * cw + 4, y * ch + 5, cw - 8, ch - 9); } }
else { const gr = g.createLinearGradient(0, y * ch, 0, (y + 1) * ch); const k = r() * 0.25; gr.addColorStop(0, 'rgb(' + Math.round(110 + k * 90) + ',' + Math.round(140 + k * 80) + ',165)'); gr.addColorStop(1, '#22313f'); g.fillStyle = gr; g.fillRect(x * cw + 2, y * ch + 4, cw - 4, ch - 6); }
}
}, true);
}
function addBuilding(mb, x, z, w, d, h, ang, col, roof, o) {
o = o || {}; const by = o.base || 0, tu = o.tu || 24, tv = o.tv || 28.8;
if (BLD_HOOK) { const c_ = Math.cos(ang), s_ = Math.sin(ang), g_ = (HF_BUILD && !mb.noHF ? hfSample(HF_BUILD, x, z) : 0) + by; BLD_HOOK([[-w / 2, -d / 2], [w / 2, -d / 2], [w / 2, d / 2], [-w / 2, d / 2]].map(([lx, lz]) => [x + lx * c_ + lz * s_, z - lx * s_ + lz * c_]), g_, g_ + h); }
const c = Math.cos(ang), s = Math.sin(ang); const P = (lx, ly, lz) => [x + lx * c + lz * s, by + ly, z - lx * s + lz * c];
const hw = w / 2, hd = d / 2, uh = h / tv;
const face = (ax, az, bx, bz, len) => { const u = Math.max(0.2, Math.round(len / tu * 4) / 4); mb.quad(P(ax, 0, az), P(bx, 0, bz), P(bx, h, bz), P(ax, h, az), col, [[0.002, uh], [u, uh], [u, 0.002], [0.002, 0.002]]); };
face(-hw, hd, hw, hd, w); face(hw, -hd, -hw, -hd, w); face(hw, hd, hw, -hd, d); face(-hw, -hd, -hw, hd, d);
const z0 = [[0.001, 0.001], [0.001, 0.001], [0.001, 0.001], [0.001, 0.001]];
if (o.hip) { const ap = P(0, h + Math.min(w, d) * 0.28, 0); const rc = roof || [176, 84, 54]; const e = 0.6; mb.tri(P(-hw - e, h, hd + e), P(hw + e, h, hd + e), ap, rc); mb.tri(P(hw + e, h, hd + e), P(hw + e, h, -hd - e), ap, rc); mb.tri(P(hw + e, h, -hd - e), P(-hw - e, h, -hd - e), ap, rc); mb.tri(P(-hw - e, h, -hd - e), P(-hw - e, h, hd + e), ap, rc); }
else { mb.quad(P(-hw, h, hd), P(hw, h, hd), P(hw, h, -hd), P(-hw, h, -hd), roof || [150, 150, 150], z0); if (o.crown) { mb.box(x, by + h + 1.2, z, w * 0.5, 2.4, d * 0.5, roof || [140, 140, 140], ang); } }
if (o.cornice) { const cc = col.map(v => Math.round(v * 0.86)); mb.box(x, by + h - 0.25, z, w + 0.7, 0.5, d + 0.7, cc, ang); mb.box(x, by + 4.1, z, w + 0.35, 0.3, d + 0.35, cc, ang); mb.box(x, by + 0.5, z, w + 0.12, 1.0, d + 0.12, [cc[0] * 0.8, cc[1] * 0.8, cc[2] * 0.8], ang); }
if (by > 0.5) { const st = o.stone || [150, 140, 125]; const q = (ax, az, bx, bz) => mb.quad(P(ax, -by, az), P(bx, -by, bz), P(bx, 0, bz), P(ax, 0, az), st, z0); const W2 = hw + 3, D2 = hd + 3; q(-W2, D2, W2, D2); q(W2, -D2, -W2, -D2); q(W2, D2, W2, -D2); q(-W2, -D2, -W2, D2); mb.quad(P(-W2, 0, D2), P(W2, 0, D2), P(W2, 0, -D2), P(-W2, 0, -D2), [120, 130, 90], z0); }
}
function texFacadeMed(app, lit) {
return canvasTex(app, 512, 512, (g, w, h) => {
const r = mulberry32(lit ? 61 : 60); const cw = w / 4, ch = h / 4;
g.fillStyle = lit ? '#000' : '#ffffff'; g.fillRect(0, 0, w, h);
for (let y = 0; y < 4; y++) {
if (!lit) { g.fillStyle = 'rgba(0,0,0,0.12)'; g.fillRect(0, y * ch, w, 6); }
for (let x = 0; x < 4; x++) {
const wx = x * cw + cw * 0.3, wy = y * ch + ch * 0.22, ww = cw * 0.4, wh = ch * 0.56;
if (lit) { if (r() < 0.45) { g.fillStyle = 'rgba(255,205,140,' + (0.6 + r() * 0.4) + ')'; g.fillRect(wx, wy, ww, wh); } continue; }
g.fillStyle = '#2b3138'; g.fillRect(wx, wy, ww, wh);
const open = r(); const sh = ['#3f6b4a', '#5a4632', '#6b7f86', '#3e5f7a'][Math.floor(r() * 4)];
g.fillStyle = sh; if (open < 0.6) { g.fillRect(wx - ww * 0.42, wy, ww * 0.4, wh); g.fillRect(wx + ww * 1.02, wy, ww * 0.4, wh); } else g.fillRect(wx, wy, ww, wh);
g.fillStyle = 'rgba(0,0,0,0.25)'; for (let k = 0; k < 6; k++) g.fillRect(open < 0.6 ? wx - ww * 0.42 : wx, wy + k * wh / 6, open < 0.6 ? ww * 1.84 : ww, 1.5);
if (y > 0 && r() < 0.5) { g.fillStyle = '#2a2a2a'; g.fillRect(wx - ww * 0.5, wy + wh, ww * 2, 3); for (let k = 0; k < 8; k++) g.fillRect(wx - ww * 0.5 + k * ww * 2 / 7, wy + wh - ch * 0.12, 1.5, ch * 0.12); }
}
}
g.fillStyle = lit ? '#000' : '#ffffff'; g.fillRect(0, 0, 8, 8);
}, true);
}
function noise1(a, ph) { return 0.5 + 0.22 * Math.sin(3 * a + ph[0]) + 0.14 * Math.sin(7 * a + ph[1]) + 0.08 * Math.sin(13 * a + ph[2]) + 0.06 * Math.sin(29 * a + ph[3]); }

function buildScenery(app, td, theme) {
const root = new pc.Entity('Scenery'); const out = { root }; const OSMD = osmData(td); BLD_HOOK = (P, y0, y1) => addOccluder(td, P, y0, y1);
const B = td.bounds; const cx = (B.minx + B.maxx) / 2, cz = (B.minz + B.maxz) / 2; const R0 = Math.hypot(B.maxx - B.minx, B.maxz - B.minz) / 2;
const r = mulberry32(td.N * 7 + Math.round(td.hw * 13)); const hw = td.hw, wo = td.wallOff;
const grid = new SpatialGrid(70); for (let i = 0; i < td.N; i += 2) grid.add(td.c[i][0], td.c[i][1], i);
const nearTrack = (x, z, m) => { for (const j of grid.near(x, z)) { const c = td.c[j]; if (Math.hypot(c[0] - x, c[1] - z) < m) return true; } return false; };
const distTrack = (x, z) => { let b = 1e9; for (let i = 0; i < td.N; i += 6) { const c = td.c[i]; const d = (c[0] - x) * (c[0] - x) + (c[1] - z) * (c[1] - z); if (d < b) b = d; } return Math.sqrt(b); };
const gcol = GROUND_COLS[theme.ground] || GROUND_COLS.green;
// track extremes for the coastline
let tminx = 1e9, tmaxx = -1e9, tminz = 1e9, tmaxz = -1e9; for (const c of td.c) { tminx = Math.min(tminx, c[0]); tmaxx = Math.max(tmaxx, c[0]); tminz = Math.min(tminz, c[1]); tmaxz = Math.max(tmaxz, c[1]); }
const SEA = { n: [0, -1], s: [0, 1], e: [1, 0], w: [-1, 0] }[theme.sea] || null;
const seaLine = theme.sea === 's' ? tmaxz + 110 : theme.sea === 'n' ? tminz - 110 : theme.sea === 'e' ? tmaxx + 110 : theme.sea === 'w' ? tminx - 110 : 0;
const inSea = (x, z, m) => { if (!SEA) return false; m = m || 0; return SEA[0] ? (SEA[0] > 0 ? x > seaLine - m : x < seaLine + m) : (SEA[1] > 0 ? z > seaLine - m : z < seaLine + m); };
out.inSea = inSea;
// big outer ground
{ const mb = new MB(); mb.noHF = true; const E = 14000; const gc2 = gcol.map(v => Math.round(v * 0.9)); const oq_ = (x0, z0, x1, z1) => mb.quad([x0, -0.6, z1], [x1, -0.6, z1], [x1, -0.6, z0], [x0, -0.6, z0], gc2); // a ring around the terrain, never a sheet over the valleys
oq_(cx - E, cz - E, cx + E, B.minz + 2); oq_(cx - E, B.maxz - 2, cx + E, cz + E); oq_(cx - E, B.minz + 2, B.minx + 2, B.maxz - 2); oq_(B.maxx - 2, B.minz + 2, cx + E, B.maxz - 2);
root.addChild(meshEntity(app, 'Outer Ground', mb, makeMaterial({ gloss: 0.1, cull: true }))); if (td.edgeLevel) root.children[root.children.length - 1].setLocalPosition(0, td.edgeLevel, 0); }
// sea + beach + yachts
if (SEA) {
const mb = new MB(); mb.noHF = true; const E = 14000; let a, b, c, d;
if (SEA[1]) { const z0 = seaLine, z1 = seaLine + SEA[1] * E; a = [cx - E, 0.05, z0]; b = [cx + E, 0.05, z0]; c = [cx + E, 0.05, z1]; d = [cx - E, 0.05, z1]; }
else { const x0 = seaLine, x1 = seaLine + SEA[0] * E; a = [x0, 0.05, cz - E]; b = [x0, 0.05, cz + E]; c = [x1, 0.05, cz + E]; d = [x1, 0.05, cz - E]; }
mb.quad(a, b, c, d, [24, 62, 92]); mb.quad(d, c, b, a, [24, 62, 92]);
const water = meshEntity(app, 'Sea', mb, makeMaterial({ gloss: 0.93, metal: 0.05 })); root.addChild(water); out.water = water;
const sb = new MB(); sb.noHF = true; const off = 24;
if (SEA[1]) { const z0 = seaLine - SEA[1] * off; sb.quad([cx - E, 0.04, z0], [cx + E, 0.04, z0], [cx + E, 0.04, seaLine], [cx - E, 0.04, seaLine], [214, 196, 152]); }
else { const x0 = seaLine - SEA[0] * off; sb.quad([x0, 0.04, cz - E], [x0, 0.04, cz + E], [seaLine, 0.04, cz + E], [seaLine, 0.04, cz - E], [214, 196, 152]); }
root.addChild(meshEntity(app, 'Beach', sb, makeMaterial({ gloss: 0.1 })));
const yb = new MB(); yb.noHF = true; const ny = theme.yachts ? 70 : 18;
for (let k = 0; k < ny; k++) {
const along = (r() - 0.5) * (R0 * 1.6), out2 = 40 + Math.pow(r(), 1.5) * (theme.yachts ? 500 : 1500); const x = SEA[1] ? cx + along : seaLine + SEA[0] * out2, z = SEA[1] ? seaLine + SEA[1] * out2 : cz + along;
const L = 12 + r() * 40, ang = SEA[1] ? Math.PI / 2 + (r() - 0.5) * 0.3 : (r() - 0.5) * 0.3;
yb.box(x, 1.2, z, L * 0.24, 2.4, L, [245, 245, 248], ang); yb.box(x, 3.4, z - Math.cos(ang) * L * 0.05, L * 0.18, 2.0, L * 0.5, [235, 235, 240], ang); yb.box(x, 4.5, z, L * 0.17, 0.5, L * 0.35, [40, 50, 70], ang);
if (r() < 0.4) yb.tube([x, 4, z], [x, 4 + L * 0.9, z], 0.15, [220, 220, 220]);
}
root.addChild(meshEntity(app, 'Boats', yb, makeMaterial({ gloss: 0.6 }), { castShadows: false }));
}
if (OSMD && SEA) { const sy = -(OSMD.e0 || 0); for (const nm of ['Sea', 'Boats']) { const e = root.findByName(nm); if (e) e.setLocalPosition(0, sy, 0); } const bch = root.findByName('Beach'); if (bch) bch.enabled = false; }
// distant terrain ring
{
const amp = { flat: 14, hills: 140, forest: 110, dunes: 40, mountains: 520, alps: 900 }[theme.far] || 60;
const mb = new MB(); mb.noHF = true; const NA = 180, NR = 9, Rin = R0 + 150, Rout = R0 + 3200; const ph = [r() * 6, r() * 6, r() * 6, r() * 6], ph2 = [r() * 6, r() * 6, r() * 6, r() * 6];
const cityA = Math.atan2(-(SEA ? SEA[1] : 0.3), -(SEA ? SEA[0] : 0.5)); out.cityA = cityA;
const H = (a, rr) => {
const t = clamp((rr - Rin) / 1400, 0, 1); let n = noise1(a, ph); if (theme.far === 'alps' || theme.far === 'mountains') n = Math.pow(n, 1.6) * 1.4 + 0.15 * Math.abs(Math.sin(19 * a + ph2[0]));
if (theme.far === 'forest') n += 0.08 * Math.sin(41 * a + ph2[1]) * Math.sin(rr * 0.01);
let m = 1; if (theme.city > 0.3) { const da = Math.abs(Math.atan2(Math.sin(a - cityA), Math.cos(a - cityA))); m = clamp(da / 1.2, 0.15, 1); }
const dir = [Math.cos(a), Math.sin(a)]; if (SEA && dir[0] * SEA[0] + dir[1] * SEA[1] > 0.2) return -1;
return amp * m * t * t * (3 - 2 * t) * n * (0.55 + 0.45 * Math.sin(rr / Rout * 3 + ph2[2]) ** 2);
};
const colAt = (h, rr) => {
const f = h / amp; let c;
if (theme.far === 'dunes' || theme.ground === 'sand') c = [196 - f * 30, 166 - f * 30, 118 - f * 20];
else if (theme.far === 'alps' || theme.far === 'mountains') c = f > 0.72 && theme.far === 'alps' ? [235, 238, 242] : f > 0.45 ? [116 + f * 20, 112 + f * 20, 104 + f * 20] : [64 + f * 80, 96 + f * 20, 52 + f * 40];
else if (theme.far === 'forest') c = [34 + f * 20, 64 + f * 20, 34 + f * 10];
else c = [gcol[0] * 0.75 + f * 20, gcol[1] * 0.75 + f * 10, gcol[2] * 0.75];
return c.map(v => clamp(Math.round(v), 0, 255));
};
for (let ia = 0; ia < NA; ia++) for (let ir = 0; ir < NR; ir++) {
const a0 = ia / NA * Math.PI * 2, a1 = (ia + 1) / NA * Math.PI * 2; const r0 = Rin + (Rout - Rin) * Math.pow(ir / NR, 1.4), r1 = Rin + (Rout - Rin) * Math.pow((ir + 1) / NR, 1.4);
const hs = [H(a0, r0), H(a1, r0), H(a1, r1), H(a0, r1)]; if (hs.some(h => h < 0)) continue;
const pts = [[a0, r0, hs[0]], [a1, r0, hs[1]], [a1, r1, hs[2]], [a0, r1, hs[3]]].map(([a, rr, h]) => [cx + Math.cos(a) * rr, h - 0.5, cz + Math.sin(a) * rr]);
const hm = (hs[0] + hs[1] + hs[2] + hs[3]) / 4; mb.quad(pts[3], pts[2], pts[1], pts[0], colAt(hm, r0));
}
root.addChild(meshEntity(app, 'Far Terrain', mb, makeMaterial({ gloss: 0.08 })));
}
// buildings: street-circuit facades right behind the walls + a city around
const med = theme.style === 'med';
const facade = texFacade(app, false), facadeLit = texFacade(app, true);
const winMat = makeMaterial({ map: facade, gloss: 0.7, metal: 0.15 }); winMat.emissiveMap = facadeLit; winMat.emissive = new pc.Color(0, 0, 0); winMat.update(); out.winMat = winMat;
const PAL = [[226, 222, 214], [205, 208, 212], [168, 186, 204], [236, 232, 224], [196, 186, 170], [140, 160, 178], [210, 214, 220], [180, 196, 210]];
const PAL_MED = [[240, 226, 196], [232, 200, 150], [236, 186, 160], [245, 238, 224], [222, 170, 120], [238, 214, 170], [214, 150, 120], [250, 244, 232], [230, 205, 185]];
const bmb = new MB(), mmb = new MB(); const tall = theme.tall || 1; let nb = 0;
const isStreet = !!td.def.street;
const det = new MB();
const put = (x, z, w, d, h, ang, base, near, face) => {
const isMed = med && (near || h < 45);
if (isMed) addBuilding(mmb, x, z, w, d, h, ang, PAL_MED[Math.floor(r() * PAL_MED.length)], null, { base, tu: 20, tv: 14.4, hip: r() < 0.75, cornice: true });
else if (h > 55 && !near) { const ph2 = 10 + r() * 8, col2 = PAL[Math.floor(r() * PAL.length)]; addBuilding(bmb, x, z, w * 1.5, d * 1.5, ph2, ang, col2, [110, 112, 116], { base }); const h2 = h * (0.55 + r() * 0.2); addBuilding(bmb, x, z, w, d, h2, ang, col2, [120, 122, 126], { base: base + ph2 }); if (r() < 0.6) addBuilding(bmb, x, z, w * 0.62, d * 0.62, h - h2 - ph2 + 12, ang, col2, [120, 122, 126], { base: base + ph2 + h2, crown: r() < 0.5 }); }
else addBuilding(bmb, x, z, w, d, h, ang, PAL[Math.floor(r() * PAL.length)], [120, 122, 126], { base, crown: h > 60 && r() < 0.6, cornice: near });
nb++;
if (!isMed && h > 18) { for (let k = 0; k < 3; k++) det.box(x + (r() - 0.5) * w * 0.5, base + h + 0.8, z + (r() - 0.5) * d * 0.5, 2 + r() * 3, 1.6, 2 + r() * 3, [150, 152, 156], ang); if (r() < 0.5) det.tube([x, base + h, z], [x, base + h + 6 + r() * 12, z], 0.15, [90, 90, 95]); }
if (near && face) {
const fx = face[0], fz = face[1]; const px = x + fx * w / 2, pz = z + fz * w / 2;
const ac = [[196, 40, 40], [30, 80, 160], [30, 110, 60], [214, 170, 60], [235, 235, 235]][Math.floor(r() * 5)];
det.box(px + fx * 0.75, base + 3.4, pz + fz * 0.75, 1.5, 0.14, d * 0.86, ac, ang); det.box(px + fx * 1.48, base + 3.15, pz + fz * 1.48, 0.05, 0.5, d * 0.86, ac, ang);
det.box(px + fx * 0.06, base + 1.5, pz + fz * 0.06, 0.1, 2.6, d * 0.8, [38, 44, 52], ang);
for (let fy = 6.4; fy < h - 2.5; fy += isMed ? 3.6 : 7.2) if (r() < 0.75) { det.box(px + fx * 0.45, base + fy, pz + fz * 0.45, 0.9, 0.12, d * 0.72, [232, 228, 220], ang); det.box(px + fx * 0.88, base + fy + 0.5, pz + fz * 0.88, 0.04, 0.9, d * 0.72, [40, 40, 44], ang); if (r() < 0.25) det.box(px + fx * 0.5, base + fy + 0.35, pz + fz * 0.5, 0.5, 0.5, 0.7, [60, 140, 60], ang); }
}
};
if (!OSMD && (isStreet || theme.city >= 0.4)) {
const step = Math.max(2, Math.round((isStreet ? 15 : 22) / td.ds));
for (let i = 0; i < td.N; i += step) {
if (td.fwd(td.idx(td.startIdx - Math.round(140 / td.ds)), i) * td.ds < 280) continue;
for (let s2 = 0; s2 < 2; s2++) {
if (r() > (isStreet ? 0.95 : 0.45)) continue; const sign = s2 === 0 ? 1 : -1;
const pitSide = s2 === (td.pitSide > 0 ? 0 : 1); if (pitSide && !isNaN(td.pitLat[i])) continue;
const d = 14 + r() * 14, w = 15 + r() * 10, h = (isStreet ? (med ? 12 + r() * 20 : 12 + r() * 30) : 12 + r() * 30) * Math.min(tall, 1.6);
const off = sign * (wo[s2][i] + (isStreet ? 6 : 30) + d / 2 + r() * 3); const p = td.pointAt(i, off);
if (nearTrack(p[0], p[1], hw + 8 + Math.max(w, d) * 0.55) || inSea(p[0], p[1], 20)) continue;
const t = td.t[i], nn = td.n[i]; put(p[0], p[1], w, d, h, Math.atan2(t[0], t[1]), 0, true, [-sign * nn[0], -sign * nn[1]]);
}
}
}
const nCity = OSMD ? 0 : Math.round(theme.city * (med ? 700 : 520)); // real places: only real buildings
for (let k = 0; k < nCity * 3 && nb < nCity + 500; k++) {
const a = theme.cityAll ? r() * Math.PI * 2 : out.cityA + (r() - 0.5) * (1.2 + theme.city * 1.6); const rr = R0 * (theme.cityAll ? 0.05 : 0.35) + Math.pow(r(), 0.8) * (R0 * 0.8 + 1600); const x = cx + Math.cos(a) * rr, z = cz + Math.sin(a) * rr;
if (inSea(x, z, 30)) continue; const dt2 = distTrack(x, z); if (dt2 < (OSMD ? 470 : (med ? 45 : 120))) continue;
const core = clamp(1 - (rr - R0 * 0.35) / (R0 + 1800), 0, 1);
const h = med ? (10 + Math.pow(r(), 1.6) * 34 + (r() < 0.06 ? 60 : 0)) : (14 + Math.pow(r(), 2.2) * 110 * (0.4 + core)) * tall;
const w = med ? 14 + r() * 16 : 18 + r() * 26, d = med ? 12 + r() * 14 : 18 + r() * 26;
// Mediterranean towns climb the hillside away from the sea
let base = 0; if (med && SEA && !OSMD) { const inland = SEA[0] ? (seaLine - x) * SEA[0] * -1 : (seaLine - z) * SEA[1] * -1; base = clamp(-inland - 60, 0, 900) * 0.07 * clamp((dt2 - 60) / 120, 0, 1); }
put(x, z, w, d, h, a + (r() < 0.5 ? 0 : 0.4), base, false);
}
if (bmb.count) root.addChild(meshEntity(app, 'Buildings', bmb, winMat, { uv: true, castShadows: false }));
if (det.count) root.addChild(meshEntity(app, 'Building Details', det, makeMaterial({ gloss: 0.35 }), { castShadows: true }));
if (mmb.count) { const mt = makeMaterial({ map: texFacadeMed(app, false), gloss: 0.2 }); mt.emissiveMap = texFacadeMed(app, true); mt.emissive = new pc.Color(0, 0, 0); mt.update(); out.medMat = mt; root.addChild(meshEntity(app, 'Town', mmb, mt, { uv: true, castShadows: true })); }
// landmarks + neon (emissive vertex colours)
const neonMat = new pc.StandardMaterial(); neonMat.diffuse = new pc.Color(0.1, 0.1, 0.1); neonMat.emissive = new pc.Color(1, 1, 1); neonMat.emissiveVertexColor = true; neonMat.emissiveIntensity = 0.5; neonMat.diffuseVertexColor = true; neonMat.update(); out.neonMat = neonMat;
const lm = new MB(), nm = new MB();
const spot = (dist) => { for (let k = 0; k < 60; k++) { const a = out.cityA + (r() - 0.5) * 1.4; const rr = R0 * 0.5 + dist + r() * 300; const x = cx + Math.cos(a) * rr, z = cz + Math.sin(a) * rr; if (!inSea(x, z, 60) && distTrack(x, z) > 150) return [x, z]; } return [cx + R0, cz]; };
if (theme.wheel && !OSMD) { const [x, z] = spot(200); const R = 55, yc = R + 12; for (let k = 0; k < 32; k++) { const a0 = k / 32 * Math.PI * 2, a1 = (k + 1) / 32 * Math.PI * 2; nm.tube([x + Math.cos(a0) * R, yc + Math.sin(a0) * R, z], [x + Math.cos(a1) * R, yc + Math.sin(a1) * R, z], 0.9, [255, 255, 255]); if (k % 2 === 0) lm.tube([x, yc, z], [x + Math.cos(a0) * R, yc + Math.sin(a0) * R, z], 0.35, [220, 220, 225]); if (k % 4 === 0) lm.box(x + Math.cos(a0) * R, yc + Math.sin(a0) * R - 3, z, 3, 4, 3, [200, 60, 60]); } lm.tube([x - 25, 0, z - 4], [x, yc, z], 1.4, [200, 200, 205]); lm.tube([x + 25, 0, z - 4], [x, yc, z], 1.4, [200, 200, 205]); lm.tube([x - 25, 0, z + 4], [x, yc, z], 1.4, [200, 200, 205]); lm.tube([x + 25, 0, z + 4], [x, yc, z], 1.4, [200, 200, 205]); }
if (theme.sphere && !OSMD) { const [x, z] = spot(250); nm.sphere(x, 58, z, 62, [90, 140, 255], 28); lm.box(x, 3, z, 80, 6, 80, [40, 40, 50]); }
if (theme.tower && !OSMD) { const [x, z] = spot(80); lm.tube([x, 0, z], [x, 76, z], 2.2, [210, 60, 40]); lm.cylX ? 0 : 0; lm.box(x, 78, z, 16, 4, 16, [230, 230, 235]); nm.box(x, 80.3, z, 16.2, 0.5, 16.2, [255, 120, 60]); }
if (theme.flames && !OSMD) { for (let k = 0; k < 3; k++) { const [x, z] = spot(120 + k * 10); const h = 150 + k * 25; for (let j = 0; j < 10; j++) { const f = j / 10; lm.box(x + k * 30, h * (f + 0.05), z, 34 * (1 - f * 0.7), h / 10 + 0.5, 30 * (1 - f * 0.7), [60, 100, 150]); } } }
if (theme.neon && !OSMD) { for (let k = 0; k < 40; k++) { const [x, z] = spot(k * 25); const hh = 20 + r() * 80; const cols = [[255, 40, 160], [40, 220, 255], [255, 210, 40], [160, 60, 255], [60, 255, 120]]; const c = cols[k % cols.length]; nm.box(x, hh, z, 26, 3, 26, c); nm.box(x, hh * 0.5, z + 13.2, 18, 6, 0.3, c); } }
// floodlights for night races (poles + lamp heads)
const fp = new MB(), fh = new MB();
for (let i = 0; i < td.N; i += Math.round(55 / td.ds)) {
const s = (Math.round(i / Math.round(55 / td.ds))) % 2; const sign = s === 0 ? 1 : -1; const p = td.pointAt(i, sign * (wo[s][i] + 3.5)); if (inSea(p[0], p[1])) continue;
const n = td.n[i]; const hx = -n[0] * sign * 1.2, hz = -n[1] * sign * 1.2;
fp.tube([p[0], 0, p[1]], [p[0], 18, p[1]], 0.18, [70, 72, 78]); fp.box(p[0] + hx, 18.3, p[1] + hz, 3.2, 0.25, 3.2, [60, 62, 68], Math.atan2(n[0], n[1]));
fh.box(p[0] + hx, 18.05, p[1] + hz, 3.0, 0.2, 3.0, [255, 250, 235], Math.atan2(n[0], n[1]));
}
const flood = new pc.Entity('Floodlights'); flood.addChild(meshEntity(app, 'poles', fp, makeMaterial({ gloss: 0.4, metal: 0.4 })));
const headMat = new pc.StandardMaterial(); headMat.diffuse = new pc.Color(0, 0, 0); headMat.emissive = new pc.Color(1, 1, 1); headMat.emissiveVertexColor = true; headMat.emissiveIntensity = 4; headMat.update();
flood.addChild(meshEntity(app, 'lamps', fh, headMat)); flood.enabled = false; root.addChild(flood); out.flood = flood;
// palms near the track (the real map data places the real trees instead)
if (theme.palms && !OSMD) {
const pm = new MB(); let placed = 0; const B2 = td.bounds;
for (let t = 0; t < 5000 && placed < 450 * theme.palms; t++) {
const x = lerp(B2.minx + 80, B2.maxx - 80, r()), z = lerp(B2.minz + 80, B2.maxz - 80, r()); if (nearTrack(x, z, hw + 30) || inSea(x, z, 5)) continue; placed++;
const h = 9 + r() * 7, lx = (r() - 0.5) * 1.5, lz = (r() - 0.5) * 1.5; const top = [x + lx, h, z + lz];
pm.tube([x, 0, z], top, 0.28, [120, 96, 70]);
for (let k = 0; k < 8; k++) { const a = k / 8 * Math.PI * 2 + r(); const L = 4 + r() * 1.5; const tip = [top[0] + Math.cos(a) * L, h - 1.8, top[2] + Math.sin(a) * L]; const side = [-Math.sin(a) * 0.7, 0, Math.cos(a) * 0.7]; pm.tri(top, [tip[0] + side[0], tip[1], tip[2] + side[2]], [tip[0] - side[0], tip[1], tip[2] - side[2]], k % 2 ? [56, 112, 44] : [70, 128, 52]); }
}
root.addChild(meshEntity(app, 'Palms', pm, makeMaterial({ gloss: 0.2 }), { castShadows: true }));
}
// ---------------- real-world landmarks ----------------
const tm2 = new MB(), bm2 = new MB(), glow = new MB(); const yawAt = (i) => Math.atan2(td.t[i][0], td.t[i][1]);
const startFar = (i) => td.fwd(td.idx(td.startIdx - Math.round(250 / td.ds)), i) * td.ds > 520;
const findRun = (len, maxK, avoidPit) => { const n = Math.round(len / td.ds); let best = -1, bestScore = -1; for (let i = 0; i < td.N; i += 4) { let ok2 = true; for (let j = 0; j < n; j += 2) { const ii = td.idx(i + j); if (Math.abs(td.k[ii]) > maxK || !startFar(ii) || (avoidPit && !isNaN(td.pitLat[ii]))) { ok2 = false; break; } } if (ok2) { const sc = td.fwd(td.startIdx, i); if (sc > bestScore) { bestScore = sc; best = i; } } } return best < 0 ? null : { i0: best, n }; };
if (theme.monaco) {
// the tunnel: a covered curve with lights in the roof and the hotel on top
const run = OSMD ? null : findRun(300, 1 / 110, true); // with map data the real tunnel is built from the map instead
if (run) {
const tb = new MB(); const H = 7.4;
for (let j = 0; j < run.n; j++) {
const i = td.idx(run.i0 + j), i1 = td.idx(i + 1); const L0 = wo[0][i] + 0.6, L1 = wo[0][i1] + 0.6, Q0 = wo[1][i] + 0.6, Q1 = wo[1][i1] + 0.6;
const A = td.pointAt(i, L0), Bq = td.pointAt(i1, L1), C = td.pointAt(i, -Q0), D = td.pointAt(i1, -Q1);
tb.quad([A[0], 0, A[1]], [Bq[0], 0, Bq[1]], [Bq[0], H, Bq[1]], [A[0], H, A[1]], [196, 192, 184]); tb.quad([D[0], 0, D[1]], [C[0], 0, C[1]], [C[0], H, C[1]], [D[0], H, D[1]], [196, 192, 184]);
tb.quad([A[0], H, A[1]], [Bq[0], H, Bq[1]], [D[0], H, D[1]], [C[0], H, C[1]], [92, 92, 96]); tb.quad([C[0], H + 1.6, C[1]], [D[0], H + 1.6, D[1]], [Bq[0], H + 1.6, Bq[1]], [A[0], H + 1.6, A[1]], [150, 148, 140]);
tb.quad([A[0], H, A[1]], [Bq[0], H, Bq[1]], [Bq[0], H + 1.6, Bq[1]], [A[0], H + 1.6, A[1]], [180, 176, 168]); tb.quad([D[0], H, D[1]], [C[0], H, C[1]], [C[0], H + 1.6, C[1]], [D[0], H + 1.6, D[1]], [180, 176, 168]);
if (j % 2 === 0) for (const lo of [-2.8, 2.8]) { const p = td.pointAt(i, lo); glow.box(p[0], H - 0.06, p[1], 0.35, 0.08, 1.3, [255, 226, 180], yawAt(i)); }
if (j % 6 === 0) { const p = td.pointAt(i, L0 - 0.3); glow.box(p[0], 1.0, p[1], 0.06, 0.25, 0.6, [255, 200, 120], yawAt(i)); }
}
const tunnel = meshEntity(app, 'Tunnel', tb, makeMaterial({ gloss: 0.35 }), { castShadows: true }); root.addChild(tunnel);
const mid = td.idx(run.i0 + Math.round(run.n / 2)); const pm2 = td.pointAt(mid, 0);
addBuilding(tm2, pm2[0], pm2[1], 46, 70, 26, yawAt(mid), [244, 236, 222], null, { base: H + 1.6, tu: 20, tv: 14.4 });
}
if (!OSMD) { // real map data already has the casino, the palace and the pool
// Casino square: grand building with a copper dome, gardens and palms
let ci = -1, ck = 0; for (const c of td.cornersRaw) { if (!startFar(c.apex)) continue; if (c.kmax > ck && c.kmax < 1 / 25) { ck = c.kmax; ci = c.apex; } }
if (ci >= 0) {
const c = td.cornersRaw.find(x => x.apex === ci); const out2 = c.dir === 'L' ? -1 : 1; const s2 = out2 > 0 ? 0 : 1;
const p = td.pointAt(ci, out2 * (wo[s2][ci] + 34)); const yy = yawAt(ci);
if (!nearTrack(p[0], p[1], hw + 20)) {
addBuilding(tm2, p[0], p[1], 56, 26, 17, yy, [246, 232, 204], null, { tu: 20, tv: 14.4 });
lm.sphere(p[0], 19, p[1], 7.5, [104, 148, 132], 22, 1.2); lm.tube([p[0], 17, p[1]], [p[0], 20, p[1]], 7.6, [232, 220, 196]);
for (const sx of [-24, 24]) { const q = [p[0] + Math.cos(yy) * sx, p[1] - Math.sin(yy) * sx]; lm.tube([q[0], 0, q[1]], [q[0], 25, q[1]], 3.2, [242, 228, 200]); lm.sphere(q[0], 26, q[1], 3.4, [104, 148, 132], 16, 1.4); }
const gq = td.pointAt(ci, out2 * (wo[s2][ci] + 12)); lm.box(gq[0], 0.05, gq[1], 30, 0.12, 16, [70, 130, 60], yy); lm.tube([gq[0], 0, gq[1]], [gq[0], 0.8, gq[1]], 2.2, [210, 210, 215]);
}
}
}
if (!OSMD) {
// the Rock with the Prince's Palace, and the harbour swimming pool
if (SEA) {
const along = SEA[1] ? [1, 0] : [0, 1]; const base = SEA[1] ? [tmaxx + 80, seaLine - SEA[1] * 30] : [seaLine - SEA[0] * 30, tmaxz + 80]; const bx = SEA[1] ? base[0] : base[0], bz = SEA[1] ? base[1] : base[1];
lm.sphere(bx, -30, bz, 120, [128, 120, 104], 26, 0.62); addBuilding(tm2, bx, bz, 70, 40, 16, 0, [236, 214, 176], null, { base: 44, tu: 20, tv: 14.4 });
let pi = -1, pd = 1e9; for (let i = 0; i < td.N; i += 6) { const c = td.c[i]; const d = SEA[1] ? Math.abs(seaLine - c[1]) : Math.abs(seaLine - c[0]); if (d < pd && startFar(i)) { pd = d; pi = i; } }
if (pi >= 0) { const q = [td.c[pi][0] + SEA[0] * 55, td.c[pi][1] + SEA[1] * 55]; if (!nearTrack(q[0], q[1], hw + 14)) { lm.box(q[0], 0.1, q[1], 34, 0.2, 18, [235, 235, 235], yawAt(pi)); lm.box(q[0], 0.16, q[1], 30, 0.2, 14, [40, 150, 210], yawAt(pi)); } }
}
}
}
if (theme.mbs && !OSMD) { // three towers joined by a sky park on top
const [x, z] = spot(420); const ang = out.cityA + Math.PI / 2; const ca = Math.cos(ang), sa = Math.sin(ang);
for (const k of [-1, 0, 1]) { const tx = x + ca * k * 55, tz = z - sa * k * 55; addBuilding(bm2, tx, tz, 26, 58, 195, ang, [196, 214, 226], [150, 150, 150], {}); }
lm.box(x, 199, z, 26, 6, 360, [210, 214, 220], ang + Math.PI / 2); lm.box(x + ca * 170, 199, z - sa * 170, 20, 4, 30, [210, 214, 220], ang + Math.PI / 2);
glow.box(x, 196, z, 27, 0.4, 340, [120, 200, 255], ang + Math.PI / 2);
}
if (theme.yas && !OSMD) { // hotel straddling the track with a lit grid-shell roof
const run = findRun(150, 1 / 160, true);
if (run) { for (let j = 0; j < run.n; j += 2) { const i = td.idx(run.i0 + j); const L = td.pointAt(i, wo[0][i] + 14), Rr = td.pointAt(i, -(wo[1][i] + 14)); const mids = []; for (let k = 0; k <= 8; k++) { const f = k / 8; mids.push([lerp(L[0], Rr[0], f), 30 + Math.sin(f * Math.PI) * 10, lerp(L[1], Rr[1], f)]); } for (let k = 0; k < 8; k++) (j % 6 === 0 ? glow : lm).tube(mids[k], mids[k + 1], 0.18, j % 6 === 0 ? [90, 120, 255] : [220, 225, 235]); }
const m1 = td.idx(run.i0 + Math.round(run.n / 2)); for (const sg of [1, -1]) { const s3 = sg > 0 ? 0 : 1; const p = td.pointAt(m1, sg * (wo[s3][m1] + 22)); addBuilding(bm2, p[0], p[1], 20, 140, 30, yawAt(m1), [236, 238, 242], [200, 200, 205], {}); } }
}
if (theme.stadium && !OSMD) { // grandstand bowl wrapped around the slowest corner
let sc2 = null; for (const c of td.cornersRaw) if (startFar(c.apex) && (!sc2 || c.vIdeal < sc2.vIdeal)) sc2 = c;
if (sc2) { const outS = sc2.dir === 'L' ? -1 : 1, s4 = outS > 0 ? 0 : 1; const sm = new MB(); const i0 = sc2.start - Math.round(40 / td.ds), i1 = sc2.end + Math.round(40 / td.ds);
for (let i = i0; i < i1; i += 2) { const a1 = td.idx(i), b1 = td.idx(i + 2); for (let row = 0; row < 14; row++) { const o1 = wo[s4][a1] + 5 + row * 0.95, o2 = wo[s4][b1] + 5 + row * 0.95; const P1 = td.pointAt(a1, outS * o1), P2 = td.pointAt(b1, outS * o2); const y0 = 1 + row * 0.6; sm.quad([P1[0], y0, P1[1]], [P2[0], y0, P2[1]], [P2[0], y0 + 0.6, P2[1]], [P1[0], y0 + 0.6, P1[1]], [255, 255, 255], [[0, 0], [1, 0], [1, 0.25], [0, 0.25]]); const P3 = td.pointAt(a1, outS * (o1 + 0.95)), P4 = td.pointAt(b1, outS * (o2 + 0.95)); sm.quad([P1[0], y0 + 0.6, P1[1]], [P2[0], y0 + 0.6, P2[1]], [P4[0], y0 + 0.6, P4[1]], [P3[0], y0 + 0.6, P3[1]], [120, 124, 130], [[0.01, 0.01], [0.01, 0.01], [0.01, 0.01], [0.01, 0.01]]); } const T1 = td.pointAt(a1, outS * (wo[s4][a1] + 19)), T2 = td.pointAt(b1, outS * (wo[s4][b1] + 19)); lm.quad([T1[0], 0, T1[1]], [T2[0], 0, T2[1]], [T2[0], 13, T2[1]], [T1[0], 13, T1[1]], [210, 212, 216]); lm.quad([T1[0], 13, T1[1]], [T2[0], 13, T2[1]], [td.pointAt(b1, outS * (wo[s4][b1] + 5))[0], 15, td.pointAt(b1, outS * (wo[s4][b1] + 5))[1]], [td.pointAt(a1, outS * (wo[s4][a1] + 5))[0], 15, td.pointAt(a1, outS * (wo[s4][a1] + 5))[1]], [235, 235, 240]); }
root.addChild(meshEntity(app, 'Stadium', sm, makeMaterial({ map: texCrowd(app), gloss: 0.2 }), { uv: true })); }
}
if (theme.wing && !OSMD) { // the long wing-roofed pit building
const sideS = td.pitSide; for (let j = 0; j < Math.round(380 / td.ds); j += 3) { const i = td.idx(td.pitTo + Math.round(30 / td.ds) + j); const p = td.pointAt(i, sideS * (Math.abs(td.pitOff) + td.pitHalf + 26)); const f = j / Math.round(380 / td.ds); lm.box(p[0], 7, p[1], 18, 14, td.ds * 3.05, [226, 230, 236], yawAt(i)); lm.box(p[0], 14.5 + Math.sin(f * Math.PI * 3) * 2.2, p[1], 24, 0.8, td.ds * 3.1, [190, 196, 204], yawAt(i)); glow.box(p[0] - td.n[i][0] * sideS * 9.2, 7, p[1] - td.n[i][1] * sideS * 9.2, 0.2, 8, td.ds * 3, [150, 190, 230], yawAt(i)); }
}
{   // sponsor footbridges over the straights
const btex = canvasTex(app, 1024, 512, (g, w, h) => { for (let k = 0; k < 4; k++) { const sp = SPONSORS[(k * 2 + 1) % SPONSORS.length]; g.fillStyle = sp[1]; g.fillRect(0, k * 128, w, 128); g.fillStyle = 'rgba(255,255,255,0.18)'; g.fillRect(0, k * 128, w, 8); g.fillStyle = 'rgba(0,0,0,0.25)'; g.fillRect(0, k * 128 + 120, w, 8); g.fillStyle = sp[2]; g.font = '900 86px Arial'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(sp[0], w / 2, k * 128 + 66); } }, false);
const bb = new MB(); let placed = 0, lastB = -1;
for (let i = 0; i < td.N && placed < (OSMD ? 0 : 3); i += Math.round(40 / td.ds)) {
if (!startFar(i) || !isNaN(td.pitLat[i])) continue; let ok3 = true; for (let j = -20; j <= 20; j += 4) if (Math.abs(td.k[td.idx(i + j)]) > 1 / 400) ok3 = false; if (!ok3) continue;
if (lastB >= 0 && td.fwd(lastB, i) * td.ds < 800) continue; lastB = i; const kk = placed % 4; placed++;
const L = td.pointAt(i, wo[0][i] + 2.6), Rr = td.pointAt(i, -(wo[1][i] + 2.6)); const yy = yawAt(i), t = td.t[i];
for (const P of [L, Rr]) { lm.box(P[0], 4.6, P[1], 2.4, 9.2, 2.4, [214, 217, 222], yy); lm.box(P[0], 1.2, P[1], 0.9, 2.4, 0.05 + 2.42, [60, 64, 70], yy); }
const mx = (L[0] + Rr[0]) / 2, mz = (L[1] + Rr[1]) / 2, span = Math.hypot(L[0] - Rr[0], L[1] - Rr[1]);
lm.box(mx, 8.6, mz, span + 2.4, 0.4, 2.8, [190, 194, 200], yy); lm.box(mx, 9.6, mz, span + 2.4, 0.1, 0.1, [80, 84, 90], yy);
for (const sg of [-1, 1]) { const ox = t[0] * 1.42 * sg, oz = t[1] * 1.42 * sg; const v0 = kk * 0.25 + 0.005, v1 = kk * 0.25 + 0.245; const uL = sg < 0 ? 0 : 1, uR = 1 - uL; bb.quad([L[0] + ox, 6.6, L[1] + oz], [Rr[0] + ox, 6.6, Rr[1] + oz], [Rr[0] + ox, 8.4, Rr[1] + oz], [L[0] + ox, 8.4, L[1] + oz], [255, 255, 255], [[uL, v1], [uR, v1], [uR, v0], [uL, v0]]); lm.tube([L[0] + ox * 0.95, 9.6, L[1] + oz * 0.95], [Rr[0] + ox * 0.95, 9.6, Rr[1] + oz * 0.95], 0.05, [80, 84, 90]); }
}
if (bb.count) root.addChild(meshEntity(app, 'Bridges', bb, makeMaterial({ map: btex, gloss: 0.4 }), { uv: true, castShadows: true }));
}
if (OSMD) { /* real buildings only */ } else if (tm2.count && out.medMat) root.addChild(meshEntity(app, 'Town2', tm2, out.medMat, { uv: true, castShadows: true }));
else if (tm2.count) root.addChild(meshEntity(app, 'Town2', tm2, winMat, { uv: true }));
if (bm2.count) root.addChild(meshEntity(app, 'Towers2', bm2, winMat, { uv: true }));
if (glow.count) { const gm = new pc.StandardMaterial(); gm.diffuse = new pc.Color(0.1, 0.1, 0.1); gm.emissive = new pc.Color(1, 1, 1); gm.emissiveVertexColor = true; gm.emissiveIntensity = 1.2; gm.diffuseVertexColor = true; gm.update(); out.lmMat = gm; root.addChild(meshEntity(app, 'Glow', glow, gm)); }
if (lm.count) root.addChild(meshEntity(app, 'Landmarks', lm, makeMaterial({ gloss: 0.5, metal: 0.2 })));
if (nm.count) root.addChild(meshEntity(app, 'Neon', nm, neonMat));
if (OSMD) buildOSMWorld(app, td, theme, root, out);
BLD_HOOK = null;
return out;
}

// rain: two stacked columns of streaks that follow the camera
class Rain {
constructor(app) {
this.root = new pc.Entity('Rain'); app.root.addChild(this.root); this.H = 26; this.S = 46;
const mb = new MB(); const r = mulberry32(5);
for (let k = 0; k < 2600; k++) {
const x = (r() - 0.5) * this.S, z = (r() - 0.5) * this.S, y = r() * this.H, L = 0.6 + r() * 0.7, w = 0.012;
const a = r() * Math.PI; const dx = Math.cos(a) * w, dz = Math.sin(a) * w;
mb.quad([x - dx, y, z - dz], [x + dx, y, z + dz], [x + dx, y + L, z + dz], [x - dx, y + L, z - dz], [200, 208, 220]);
}
const m = new pc.StandardMaterial(); m.diffuse = new pc.Color(0, 0, 0); m.emissive = new pc.Color(0.75, 0.78, 0.85); m.emissiveVertexColor = false; m.opacity = 0.32; m.blendType = pc.BLEND_NORMAL; m.depthWrite = false; m.cull = pc.CULLFACE_NONE; m.useFog = false; m.update();
this.a = meshEntity(app, 'rainA', mb, m); this.b = meshEntity(app, 'rainB', mb, m); this.a.render.castShadows = false; this.b.render.castShadows = false;
this.root.addChild(this.a); this.root.addChild(this.b); this.root.enabled = false; this.t = 0;
}
update(dt, camPos) {
if (!this.root.enabled) return; this.t += dt; const H = this.H; const off = (this.t * 21) % H; const base = camPos.y - H * 0.5;
this.root.setPosition(camPos.x, 0, camPos.z); this.a.setLocalPosition(0, base - off, 0); this.b.setLocalPosition(0, base - off + H, 0);
}
}

function seaInfo(td) {
if (td._sea !== undefined) return td._sea; const S = { n: [0, -1], s: [0, 1], e: [1, 0], w: [-1, 0] }[CUR_THEME.sea]; if (!S) return (td._sea = null);
let a = 1e9, b = -1e9, c = 1e9, d = -1e9; for (const p of td.c) { a = Math.min(a, p[0]); b = Math.max(b, p[0]); c = Math.min(c, p[1]); d = Math.max(d, p[1]); }
const line = CUR_THEME.sea === 's' ? d + 110 : CUR_THEME.sea === 'n' ? c - 110 : CUR_THEME.sea === 'e' ? b + 110 : a - 110; return (td._sea = { S, line });
}
function seaTest(td, x, z, m) { const s = seaInfo(td); if (!s) return false; m = m || 0; return s.S[0] ? (s.S[0] > 0 ? x > s.line - m : x < s.line + m) : (s.S[1] > 0 ? z > s.line - m : z < s.line + m); }

// elevation profiles: [fraction of the lap from the start line, height in metres]
const ELEV = {
spa: [[0, 0], [0.025, 3], [0.06, -8], [0.1, -19], [0.13, 14], [0.2, 22], [0.27, 30], [0.33, 14], [0.4, 0], [0.47, -18], [0.55, -30], [0.63, -48], [0.7, -44], [0.8, -34], [0.88, -20], [0.94, -8]],
monaco: [[0, 0], [0.05, 6], [0.12, 24], [0.19, 40], [0.24, 33], [0.29, 20], [0.34, 12], [0.4, 3], [0.5, 2], [0.6, 0], [0.75, 1], [0.88, 3], [0.95, 1]],
cota: [[0, 0], [0.03, 18], [0.05, 32], [0.1, 18], [0.2, 6], [0.3, 0], [0.5, -6], [0.7, -4], [0.85, -2]],
interlagos: [[0, 0], [0.06, -14], [0.15, -22], [0.26, -30], [0.36, -18], [0.5, -6], [0.62, -12], [0.75, -22], [0.86, -26], [0.94, -10]],
suzuka: [[0, 0], [0.06, -6], [0.15, 10], [0.25, 14], [0.33, 4], [0.4, -3], [0.5, 6], [0.6, 16], [0.72, 8], [0.82, 0], [0.92, -3]],
redbullring: [[0, 0], [0.08, 18], [0.18, 42], [0.25, 58], [0.35, 46], [0.48, 30], [0.62, 18], [0.78, 10], [0.9, 4]],
barcelona: [[0, 0], [0.1, -6], [0.2, 9], [0.32, 14], [0.42, 16], [0.55, 2], [0.68, 6], [0.8, 12], [0.9, 6]],
hungaroring: [[0, 0], [0.07, -14], [0.15, -20], [0.25, -4], [0.32, 10], [0.45, 6], [0.6, 0], [0.72, -6], [0.86, -2]],
zandvoort: [[0, 0], [0.12, 5], [0.18, 9], [0.3, 4], [0.4, 12], [0.55, 6], [0.7, 2], [0.85, 8], [0.93, 3]],
baku: [[0, 0], [0.2, 4], [0.3, 16], [0.38, 22], [0.48, 10], [0.6, 2], [0.8, 0]],
madrid: [[0, 0], [0.2, 6], [0.35, 12], [0.5, 4], [0.7, 8], [0.85, 2]],
bahrain: [[0, 0], [0.1, 3], [0.22, 9], [0.4, 4], [0.6, 6], [0.8, 2]],
silverstone: [[0, 0], [0.25, 3], [0.5, -2], [0.75, 4]], monza: [[0, 0], [0.3, 3], [0.6, -2], [0.85, 2]], mexico: [[0, 0], [0.3, 4], [0.6, 2], [0.8, 5]],
lakeside: [[0, 0], [0.2, 6], [0.45, 12], [0.7, 4]], yasmarina: [[0, 0], [0.4, 4], [0.7, 2]], lusail: [[0, 0], [0.3, 4], [0.6, -2]], miami: [[0, 0], [0.35, 3], [0.7, 6]], jeddah: [[0, 0], [0.5, 3]],
melbourne: [[0, 0], [0.5, 2]], shanghai: [[0, 0], [0.5, 2]], montreal: [[0, 0], [0.5, 1]], singapore: [[0, 0], [0.5, 2]], lasvegas: [[0, 0], [0.5, 1]]
};
const HILLS = { flat: 4, hills: 22, forest: 34, dunes: 12, mountains: 30, alps: 45 };
function periodicSpline(keys, u) {
const n = keys.length; if (n === 1) return keys[0][1];
let k = n - 1; for (let i = 0; i < n; i++) if (keys[i][0] <= u) k = i;
const K = (j) => { const jj = ((j % n) + n) % n; return keys[jj]; }; const a = K(k), b = K(k + 1); let ua = a[0], ub = b[0]; if (ub <= ua) ub += 1; let uu = u; if (uu < ua) uu += 1;
const t = (uu - ua) / (ub - ua); const p0 = K(k - 1)[1], p1 = a[1], p2 = b[1], p3 = K(k + 2)[1]; const t2 = t * t, t3 = t2 * t;
return 0.5 * ((2 * p1) + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t2 + (-p0 + 3 * p1 - 3 * p2 + p3) * t3);
}
function makeHF(td, theme) {
const N = td.N; const h = new Float32Array(N); const OD_ = osmData(td); const SC_ = td._sc || 1, EL_ = OD_ && theme.sea ? -(OD_.e0 || 0) - 0.5 : 0; td.edgeLevel = EL_;
const E = (td.def && td.def.elevFix) || (OD_ && OD_.elev && cleanElev(OD_.elev, ELEV_RANGE[td.def.id])) || (td.def && (td.def.elev || ELEV[td.def.id])) || null;
if (E) { const keys = E.slice().sort((a, b) => a[0] - b[0]); for (let i = 0; i < N; i++) h[i] = periodicSpline(keys, td.def.reversed ? (1 - td.fwd(td.elevIdx != null ? td.elevIdx : td.startIdx, i) / N) % 1 : td.fwd(td.elevIdx != null ? td.elevIdx : td.startIdx, i) / N); for (let pass = 0; pass < 4; pass++) { const c = h.slice(); for (let i = 0; i < N; i++) { let s = 0; for (let j = -22; j <= 22; j++) s += c[td.idx(i + j)]; h[i] = s / 45; } } }
// circuits that cross over themselves (Suzuka): lift the later section into a bridge
{ const cr = new SpatialGrid(30); for (let i = 0; i < N; i += 2) cr.add(td.c[i][0], td.c[i][1], i); const lowM = new Uint8Array(N), highM = new Uint8Array(N); const done = [];
for (let i = 0; i < N; i += 2) for (const j of cr.near(td.c[i][0], td.c[i][1])) { if (j <= i || Math.min(j - i, N - j + i) < 120) continue; const d = Math.hypot(td.c[i][0] - td.c[j][0], td.c[i][1] - td.c[j][1]); if (d > 8) continue; const dot = td.t[i][0] * td.t[j][0] + td.t[i][1] * td.t[j][1]; if (Math.abs(dot) > 0.85) continue; if (done.some(([a, b]) => Math.abs(a - i) < 60 && Math.abs(b - j) < 60)) continue; done.push([i, j]); }
for (const [i, j] of done) { const W = Math.round(240 / td.ds); for (let k = -W; k <= W; k++) { const f = 0.5 + 0.5 * Math.cos(Math.PI * k / W); h[td.idx(j + k)] += 8.5 * f; } for (let k = -16; k <= 16; k++) { lowM[td.idx(i + k)] = 1; highM[td.idx(j + k)] = 1; } }
if (done.length) { td.crossLow = lowM; td.crossHigh = highM; } }
td.h = h; let mean = 0; for (let i = 0; i < N; i++) mean += h[i]; mean /= N;
const B = td.bounds, cell = 6; const nx = Math.ceil((B.maxx - B.minx) / cell) + 1, nz = Math.ceil((B.maxz - B.minz) / cell) + 1; const data = new Float32Array(nx * nz);
const grid = new SpatialGrid(70); for (let i = 0; i < N; i += 2) grid.add(td.c[i][0], td.c[i][1], i);
const amp = HILLS[theme.far] == null ? 10 : HILLS[theme.far]; const rr = mulberry32(N * 3 + 7); const ph = [rr() * 6, rr() * 6, rr() * 6, rr() * 6, rr() * 6, rr() * 6];
const noise = (x, z) => 0.5 * Math.sin(x * 0.0042 + ph[0]) * Math.cos(z * 0.0037 + ph[1]) + 0.3 * Math.sin(x * 0.011 + z * 0.007 + ph[2]) + 0.2 * Math.cos(z * 0.019 - x * 0.006 + ph[3]) + 0.12 * Math.sin(x * 0.041 + ph[4]) * Math.sin(z * 0.037 + ph[5]);
const ss = (a, b, x) => { const t = Math.max(0, Math.min(1, (x - a) / (b - a))); return t * t * (3 - 2 * t); };
// the real sea/harbour: the ground drops under the water past the quay
const SEAP_ = []; if (OD_ && OD_.sea) for (const S of OD_.sea) { const P = []; let a = 1e9, b = -1e9, c = 1e9, d = -1e9; for (let i = 0; i < S.p.length; i += 2) { const px = S.p[i] * SC_, pz = S.p[i + 1] * SC_; P.push([px, pz]); a = Math.min(a, px); b = Math.max(b, px); c = Math.min(c, pz); d = Math.max(d, pz); } if (P.length > 2) SEAP_.push({ P, a, b, c, d }); }
const SEAL_ = OD_ ? -(OD_.e0 || 0) : 0, inSeaP_ = (x, z) => { for (const s of SEAP_) if (x >= s.a && x <= s.b && z >= s.c && z <= s.d && pointInPoly(x, z, s.P)) return true; return false; };
for (let iz = 0; iz < nz; iz++) for (let ix = 0; ix < nx; ix++) {
const x = B.minx + ix * cell, z = B.minz + iz * cell; let sw = 0, sh = 0, dmin = 1e9;
let hmin = 1e9, hmax = -1e9, jN = -1; for (const j of grid.near(x, z)) { const c = td.c[j]; const d = Math.hypot(c[0] - x, c[1] - z); if (d < dmin) { dmin = d; jN = j; } const w = 1 / (Math.pow(d, 4) + 1); sw += w; sh += w * h[j]; if (d < 40) { hmin = Math.min(hmin, h[j]); hmax = Math.max(hmax, h[j]); } }
if (hmax - hmin > 3 && td.crossLow && jN >= 0 && (td.crossLow[jN] || td.crossHigh[jN])) { sh = hmin * sw; }
const edge = Math.min(x - B.minx, B.maxx - x, z - B.minz, B.maxz - z); let T = OD_ ? EL_ + (demAt(OD_, x / SC_, z / SC_) - EL_) * ss(0, 150, edge) + 0.5 * noise(x, z) : (mean + amp * noise(x, z)) * ss(0, 260, edge);
if (!OD_ && theme.sea && seaTest(td, x, z, 160)) T *= 0.0; else if (!OD_ && theme.sea && seaTest(td, x, z, 320)) T *= 0.5;
const hT = sw > 0 ? sh / sw : T; const bl = sw > 0 ? (td.def.street ? ss(48, 210, dmin) : ss(26, 135, dmin)) : 1; // street circuits: the city sits level with its roads
data[iz * nx + ix] = hT * (1 - bl) + T * bl - 0.2 * (1 - ss(td.hw + 0.5, td.hw + 3, dmin)); // ground sits just under the asphalt (no flicker, no depth tricks)
if (SEAP_.length && dmin > td.hw + 16 && inSeaP_(x, z)) data[iz * nx + ix] = Math.min(data[iz * nx + ix], SEAL_ - 3);
}
// lakes and ponds: one flat water level per lake (the middle of its shoreline), the lake bed carved under it
td.lakeLevel = {}; if (OD_ && OD_.wa) { const at = (x, z) => { const fx = (x - B.minx) / cell, fz = (z - B.minz) / cell, ix = Math.floor(fx), iz = Math.floor(fz); if (ix < 0 || iz < 0 || ix >= nx - 1 || iz >= nz - 1) return NaN; const tx = fx - ix, tz = fz - iz; return data[iz * nx + ix] * (1 - tx) * (1 - tz) + data[iz * nx + ix + 1] * tx * (1 - tz) + data[(iz + 1) * nx + ix] * (1 - tx) * tz + data[(iz + 1) * nx + ix + 1] * tx * tz; };
OD_.wa.forEach((W, wi) => { const P = []; let A = 0, a = 1e9, b = -1e9, c = 1e9, d = -1e9; for (let i = 0; i < W.p.length; i += 2) { const px = W.p[i] * SC_, pz = W.p[i + 1] * SC_; P.push([px, pz]); a = Math.min(a, px); b = Math.max(b, px); c = Math.min(c, pz); d = Math.max(d, pz); } for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; } if (Math.abs(A) / 2 < 1500 || P.length < 3) return;
const hs = P.map(p => at(p[0], p[1])).filter(v => !isNaN(v)).sort((u, v) => u - v); if (!hs.length) return; const level = hs[Math.floor(hs.length / 2)] - 0.3; td.lakeLevel[wi] = level;
for (let iz = Math.max(0, Math.floor((c - B.minz) / cell)); iz <= Math.min(nz - 1, Math.ceil((d - B.minz) / cell)); iz++) for (let ix = Math.max(0, Math.floor((a - B.minx) / cell)); ix <= Math.min(nx - 1, Math.ceil((b - B.minx) / cell)); ix++) { const x = B.minx + ix * cell, z = B.minz + iz * cell; if (!pointInPoly(x, z, P)) continue; let dm = 1e9; for (const j of grid.near(x, z)) { const cc = td.c[j]; dm = Math.min(dm, Math.hypot(cc[0] - x, cc[1] - z)); } if (dm < td.hw + 6) continue; data[iz * nx + ix] = Math.min(data[iz * nx + ix], level - 1.5); } }); }
return { x0: B.minx, z0: B.minz, cell, nx, nz, data };
}


// =====================================================================
//  DRIVER CREATOR + TRACK BUILDER (kept for this tab only: sessionStorage)
// =====================================================================
const PROFILE_DEFAULT = { first: 'Alex', last: 'Rivera', num: 7, team: 'CLR', nation: 'USA', skin: 2, suit: 'twotone', suit1: '#e2622b', suit2: '#1b1b1f', gloves: '#1b1b1f', boots: '#1b1b1f', design: 'stripe', h1: '#ffd400', h2: '#e2622b', h3: '#111111', visor: 'iridium' };
let PROFILE = Object.assign({}, PROFILE_DEFAULT);
try { const p = JSON.parse(sessionStorage.getItem('f1racer.driver') || 'null'); if (p) Object.assign(PROFILE, p); } catch (e) { }
function saveProfile() { try { sessionStorage.setItem('f1racer.driver', JSON.stringify(PROFILE)); } catch (e) { } }
function playerCode() { return (PROFILE.last || 'YOU').replace(/[^A-Za-z]/g, '').slice(0, 3).toUpperCase() || 'YOU'; }
function playerFull() { return (PROFILE.first ? PROFILE.first[0].toUpperCase() + '. ' : '') + (PROFILE.last || 'You'); }
const SKINS = [[244, 214, 190], [228, 186, 150], [198, 150, 110], [150, 104, 70], [102, 68, 46]];
const VISORS = { dark: [25, 28, 34], iridium: [210, 150, 40], blue: [40, 110, 230], clear: [150, 170, 185], red: [210, 40, 40] };
const NATIONS = ['USA', 'GBR', 'NED', 'GER', 'ITA', 'FRA', 'ESP', 'MEX', 'BRA', 'CAN', 'AUS', 'JPN', 'MON', 'FIN', 'CHN', 'THA', 'NZL', 'ARG', 'DEN', 'BEL'];

function uvSphere(mb, cx, cy, cz, r, seg, col, sy) {
const base = mb.count, rings = Math.floor(seg / 2);
for (let j = 0; j <= rings; j++) { const th = j / rings * Math.PI; for (let k = 0; k <= seg; k++) { const ph = k / seg * Math.PI * 2; const nx = Math.sin(th) * Math.sin(ph), ny = Math.cos(th), nz = Math.sin(th) * Math.cos(ph); mb._v(cx + nx * r, cy + ny * r * (sy || 1), cz + nz * r, nx, ny, nz, col, k / seg, j / rings); } }
for (let j = 0; j < rings; j++) for (let k = 0; k < seg; k++) { const a = base + j * (seg + 1) + k, b = a + seg + 1; mb.i.push(a, b, a + 1, a + 1, b, b + 1); }
}
function texHelmet(app, P) {
return canvasTex(app, 1024, 512, (g, w, h) => {
g.fillStyle = P.h1; g.fillRect(0, 0, w, h);
g.fillStyle = P.h2; g.strokeStyle = P.h3;
const d = P.design;
if (d === 'stripe') { for (const x of [0, w / 2, w]) { g.fillRect(x - w * 0.035, 0, w * 0.07, h * 0.62); } g.fillStyle = P.h3; for (const x of [0, w / 2, w]) { g.fillRect(x - w * 0.045, 0, w * 0.01, h * 0.62); g.fillRect(x + w * 0.035, 0, w * 0.01, h * 0.62); } }
else if (d === 'halves') { g.fillRect(0, 0, w, h * 0.36); g.fillStyle = P.h3; g.fillRect(0, h * 0.36, w, h * 0.025); }
else if (d === 'split') { g.fillRect(0, 0, w / 2, h); g.fillStyle = P.h3; g.fillRect(w / 2 - 6, 0, 12, h); g.fillRect(0, 0, 6, h); }
else if (d === 'chevron') { g.beginPath(); for (let k = 0; k <= 16; k++) { const x = k / 16 * w; g.lineTo(x, h * (k % 2 ? 0.32 : 0.46)); } for (let k = 16; k >= 0; k--) { const x = k / 16 * w; g.lineTo(x, h * (k % 2 ? 0.44 : 0.58)); } g.fill(); }
else if (d === 'stars') { const r = mulberry32(9); for (let k = 0; k < 26; k++) { const x = r() * w, y = 20 + r() * h * 0.6, s = 14 + r() * 26; g.beginPath(); for (let j = 0; j < 10; j++) { const a = j / 10 * Math.PI * 2 - Math.PI / 2, rr = j % 2 ? s * 0.42 : s; g.lineTo(x + Math.cos(a) * rr, y + Math.sin(a) * rr); } g.fill(); } }
else if (d === 'flames') { for (let k = 0; k < 18; k++) { const x0 = k / 18 * w; g.beginPath(); g.moveTo(x0 - 20, h); g.quadraticCurveTo(x0 + 30, h * 0.6, x0 + 5, h * (0.28 + (k % 3) * 0.06)); g.quadraticCurveTo(x0 + 40, h * 0.6, x0 + 60, h); g.fill(); g.lineWidth = 4; g.stroke(); } }
else if (d === 'checker') { const c = w / 32; for (let y = 0; y < 6; y++) for (let x = 0; x < 32; x++) if ((x + y) % 2) g.fillRect(x * c, h * 0.08 + y * c, c, c); }
// bottom trim + numbers on the sides + name on the back
g.fillStyle = P.h3; g.fillRect(0, h * 0.8, w, h * 0.2);
g.font = '900 ' + Math.round(h * 0.16) + 'px Arial'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.lineWidth = 8; g.strokeStyle = P.h3; g.fillStyle = '#ffffff';
for (const x of [w * 0.25, w * 0.75]) { g.strokeText(String(P.num), x, h * 0.5); g.fillText(String(P.num), x, h * 0.5); }
g.font = '800 ' + Math.round(h * 0.07) + 'px Arial'; g.fillStyle = P.h1; g.fillText((P.last || '').toUpperCase(), w * 0.5, h * 0.88);
}, false);
}
function buildDriverModel(app, P) {
const root = new pc.Entity('Driver');
const s1 = hexToRgb(P.suit1), s2 = hexToRgb(P.suit2), gl = hexToRgb(P.gloves), bt = hexToRgb(P.boots), sk = SKINS[P.skin] || SKINS[2];
const mb = new MB(); const two = P.suit !== 'solid';
const hexa = (y0, y1, w0, d0, w1, d1, col, dz) => { dz = dz || 0; mb.hexa([[-w0, y0, d0 + dz], [w0, y0, d0 + dz], [w0, y0, -d0 + dz], [-w0, y0, -d0 + dz], [-w1, y1, d1 + dz], [w1, y1, d1 + dz], [w1, y1, -d1 + dz], [-w1, y1, -d1 + dz]], col); };
// boots + legs (rounded)
for (const x of [-0.105, 0.105]) {
const sg = Math.sign(x);
mb.box(x, 0.055, 0.045, 0.12, 0.11, 0.27, bt); mb.box(x, 0.13, 0.0, 0.13, 0.08, 0.16, bt);
mb.tube([x, 0.15, 0], [x, 0.56, 0.025], 0.068, s1); mb.sphere(x, 0.56, 0.025, 0.074, s1, 10); mb.tube([x, 0.56, 0.025], [x * 0.95, 1.0, 0], 0.085, s1);
if (two) { mb.tube([x + sg * 0.066, 0.16, 0], [x + sg * 0.066, 0.56, 0.025], 0.012, s2); mb.tube([x + sg * 0.082, 0.56, 0.025], [x * 0.95 + sg * 0.082, 0.98, 0], 0.012, s2); }
}
// hips, torso, chest band, shoulders
hexa(0.93, 1.06, 0.2, 0.115, 0.19, 0.11, s1);
hexa(1.04, 1.09, 0.195, 0.113, 0.195, 0.113, [28, 28, 30]);
hexa(1.07, 1.42, 0.18, 0.11, 0.235, 0.13, s1);
hexa(1.4, 1.58, 0.235, 0.13, 0.19, 0.11, P.suit === 'twotone' ? s2 : s1);
if (P.suit === 'stripe') { mb.box(0, 1.27, 0.122, 0.08, 0.5, 0.012, s2); mb.box(0, 1.27, -0.122, 0.08, 0.5, 0.012, s2); }
mb.box(-0.09, 1.34, 0.124, 0.11, 0.05, 0.01, [250, 250, 250]); mb.box(0.1, 1.22, 0.116, 0.09, 0.045, 0.01, [250, 210, 0]);
// arms + gloves
for (const x of [-0.25, 0.25]) {
const sg = Math.sign(x);
mb.sphere(x, 1.5, 0, 0.078, P.suit === 'twotone' ? s2 : s1, 10);
mb.tube([x, 1.5, 0], [x * 1.12, 1.2, 0.03], 0.062, s1); mb.sphere(x * 1.12, 1.2, 0.03, 0.06, s1, 8); mb.tube([x * 1.12, 1.2, 0.03], [x * 1.16, 0.95, 0.08], 0.052, s1);
if (two) mb.tube([x + sg * 0.06, 1.48, 0], [x * 1.12 + sg * 0.058, 1.2, 0.03], 0.012, s2);
mb.sphere(x * 1.17, 0.9, 0.09, 0.058, gl, 10);
}
// neck (balaclava)
mb.tube([0, 1.56, 0], [0, 1.66, 0.01], 0.06, [235, 235, 235]);
root.addChild(meshEntity(app, 'suit', mb, makeMaterial({ gloss: 0.3 }), { castShadows: true }));
// helmet
const hm = new MB(); uvSphere(hm, 0, 1.77, 0, 0.155, 28, [255, 255, 255], 1.08);
const hmat = makeMaterial({ map: texHelmet(app, P), gloss: 0.9, clearCoat: true }); root.helmetTex = hmat.diffuseMap;
root.addChild(meshEntity(app, 'helmet', hm, hmat, { uv: true, castShadows: true }));
const vm = new MB(); vm.box(0, 1.775, 0.128, 0.21, 0.075, 0.06, VISORS[P.visor] || VISORS.dark); vm.box(0, 1.69, 0.12, 0.17, 0.06, 0.07, hexToRgb(P.h3));
root.addChild(meshEntity(app, 'visor', vm, makeMaterial({ gloss: 0.96, metal: P.visor === 'clear' ? 0.1 : 0.85 })));
return root;
}

// ------------------------------------------------------------- creator UI
const CREATOR_CSS = '#f1crt{position:absolute;left:.8em;top:.8em;bottom:.8em;width:24em;overflow:auto;pointer-events:auto;padding:1em}#f1crt h2{margin:.1em 0 .4em;font-size:1.5em}#f1crt h2 span{color:#e2622b}#f1crt label{display:block;font-size:.8em;opacity:.7;margin:.6em 0 .2em;letter-spacing:.06em}#f1crt input[type=text],#f1crt input[type=number],#f1crt select{font:inherit;width:100%;box-sizing:border-box;padding:.35em .5em;border-radius:.35em;border:1px solid #444;background:#1b1d24;color:#fff}#f1crt .row{display:flex;gap:.4em}#f1crt .row>*{flex:1}#f1crt .sw{display:flex;gap:.3em;flex-wrap:wrap}#f1crt .sw button{width:2em;height:2em;border-radius:50%;border:2px solid #333;padding:0}#f1crt .sw button.sel{border-color:#fff}#f1crt input[type=color]{width:100%;height:2.1em;border:none;background:none;padding:0}#f1crt .opts button{margin:.15em}#f1crt .done{width:100%;margin-top:1em;padding:.7em;font-size:1.1em}' +
'#f1bld{position:absolute;inset:0;background:rgba(8,9,12,.94);pointer-events:auto;display:flex;gap:1em;padding:1em;box-sizing:border-box}#f1bld canvas{flex:0 0 auto;width:min(calc(100vw - 23em),calc((100vh - 2em) * 1.5));aspect-ratio:3/2;height:auto;background:#0f2416;border-radius:.6em;cursor:crosshair;align-self:center}#f1bld{justify-content:center}#f1bld .side{width:19em;display:flex;flex-direction:column;gap:.5em}#f1bld h2{margin:0;font-size:1.5em}#f1bld h2 span{color:#e2622b}#f1bld label{font-size:.8em;opacity:.7;letter-spacing:.06em}#f1bld input[type=text]{font:inherit;padding:.35em .5em;border-radius:.35em;border:1px solid #444;background:#1b1d24;color:#fff}#f1bld .msg{min-height:2.6em;font-weight:700}#f1bld .tips{font-size:.85em;opacity:.75;line-height:1.5}';

function openCreator(hud) {
const g = hud.g; g.creatorOpen = true; if (hud.menu) hud.menu.style.display = 'none';
if (!hud._crtCss) { const st = document.createElement('style'); st.textContent = CREATOR_CSS; document.head.appendChild(st); hud._crtCss = st; }
let el = document.getElementById('f1crt'); if (!el) { el = document.createElement('div'); el.id = 'f1crt'; el.className = 'pan'; hud.root.appendChild(el); }
el.style.display = 'block';
const P = PROFILE; const refresh = () => { saveProfile(); g.updateDriverPreview(); };
const colorRow = (k, label) => '<div><label>' + label + '</label><input type="color" data-c="' + k + '" value="' + P[k] + '"></div>';
const opt = (k, v, label) => '<button data-o="' + k + '" data-v="' + v + '" class="' + (String(P[k]) === String(v) ? 'sel' : '') + '">' + label + '</button>';
const render = () => {
el.innerHTML = '<h2>MY <span>DRIVER</span></h2>' +
'<div class="row"><div><label>FIRST NAME</label><input type="text" maxlength="14" data-t="first" value="' + P.first + '"></div><div><label>LAST NAME</label><input type="text" maxlength="16" data-t="last" value="' + P.last + '"></div></div>' +
'<div class="row"><div><label>RACE NUMBER</label><input type="number" min="1" max="99" data-t="num" value="' + P.num + '"></div><div><label>NATIONALITY</label><select data-s="nation">' + NATIONS.map(n => '<option' + (n === P.nation ? ' selected' : '') + '>' + n + '</option>').join('') + '</select></div></div>' +
'<label>TEAM (car livery)</label><select data-s="team">' + TEAMS.map(t => '<option value="' + t.short + '"' + (t.short === P.team ? ' selected' : '') + '>' + t.name + '</option>').join('') + '</select>' +
'<label>SKIN TONE</label><div class="sw">' + SKINS.map((c, i) => '<button data-skin="' + i + '" class="' + (P.skin === i ? 'sel' : '') + '" style="background:rgb(' + c.join(',') + ')"></button>').join('') + '</div>' +
'<label>HELMET DESIGN</label><div class="opts">' + [['stripe', 'Stripe'], ['halves', 'Halves'], ['split', 'Split'], ['chevron', 'Chevron'], ['stars', 'Stars'], ['flames', 'Flames'], ['checker', 'Checker'], ['solid', 'Plain']].map(d => opt('design', d[0], d[1])).join('') + '</div>' +
'<div class="row">' + colorRow('h1', 'HELMET MAIN') + colorRow('h2', 'HELMET DESIGN') + colorRow('h3', 'HELMET TRIM') + '</div>' +
'<label>VISOR</label><div class="opts">' + [['dark', 'Dark'], ['iridium', 'Gold'], ['blue', 'Blue mirror'], ['red', 'Red mirror'], ['clear', 'Clear']].map(d => opt('visor', d[0], d[1])).join('') + '</div>' +
'<label>RACE SUIT</label><div class="opts">' + [['twotone', 'Two-tone'], ['stripe', 'Racing stripe'], ['solid', 'Solid']].map(d => opt('suit', d[0], d[1])).join('') + '</div>' +
'<div class="row">' + colorRow('suit1', 'SUIT MAIN') + colorRow('suit2', 'SUIT DETAIL') + '</div><div class="row">' + colorRow('gloves', 'GLOVES') + colorRow('boots', 'BOOTS') + '</div>' +
'<div class="opts" style="margin-top:.6em"><button id="f1rnd">Randomize</button><button id="f1teamc">Match team colours</button></div>' +
'<button class="go done" id="f1crtdone">DONE</button><div class="sub" style="margin-top:.5em">Kept while this tab is open.</div>';
el.querySelectorAll('input[data-t]').forEach(i => i.oninput = () => { const k = i.dataset.t; P[k] = k === 'num' ? clamp(Math.round(+i.value || 1), 1, 99) : i.value.slice(0, 16); refresh(); });
el.querySelectorAll('select[data-s]').forEach(i => i.onchange = () => { P[i.dataset.s] = i.value; refresh(); });
el.querySelectorAll('input[data-c]').forEach(i => i.oninput = () => { P[i.dataset.c] = i.value; refresh(); });
el.querySelectorAll('button[data-o]').forEach(b => b.onclick = () => { P[b.dataset.o] = b.dataset.v; refresh(); render(); });
el.querySelectorAll('button[data-skin]').forEach(b => b.onclick = () => { P.skin = +b.dataset.skin; refresh(); render(); });
el.querySelector('#f1rnd').onclick = () => { const r = Math.random, hx = () => '#' + Math.floor(r() * 0xffffff).toString(16).padStart(6, '0'); Object.assign(P, { h1: hx(), h2: hx(), h3: r() < 0.5 ? '#111111' : '#ffffff', suit1: hx(), suit2: hx(), gloves: hx(), design: ['stripe', 'halves', 'split', 'chevron', 'stars', 'flames', 'checker'][Math.floor(r() * 7)], visor: Object.keys(VISORS)[Math.floor(r() * 5)], suit: ['twotone', 'stripe', 'solid'][Math.floor(r() * 3)], num: 2 + Math.floor(r() * 97) }); refresh(); render(); };
el.querySelector('#f1teamc').onclick = () => { const t = TEAMS.find(t => t.short === P.team) || TEAMS[0]; Object.assign(P, { suit1: t.c1, suit2: t.c2, gloves: t.c2, boots: t.c2, h2: t.c1 }); refresh(); render(); };
el.querySelector('#f1crtdone').onclick = () => { el.style.display = 'none'; g.creatorOpen = false; g.applyProfile(); hud.showMenu(); };
};
render(); g.updateDriverPreview();
}

// ------------------------------------------------------------- track builder UI
function validateCustom(def) {
if (def.pts.length < 6) return { err: 'Add at least 6 points.' };
let td; try { td = new TrackData(def); } catch (e) { return { err: 'That shape does not work. Try smoother corners.' }; }
let minR = 1e9; for (const c of td.cornersRaw) minR = Math.min(minR, c.radius);
let minSep = 1e9; const N = td.N, st = 3, gap = Math.round(150 / td.ds);
for (let i = 0; i < N; i += st) for (let j = i + gap; j < N; j += st) { if (N - (j - i) < gap) continue; const d = Math.hypot(td.c[i][0] - td.c[j][0], td.c[i][1] - td.c[j][1]); if (d < minSep) minSep = d; }
if (minSep < 42) return { err: 'The track crosses itself or two parts are too close. Spread them apart.' };
if (minR < 11) return { err: 'One corner is too tight for an F1 car. Smooth it out a bit.' };
return { td };
}
function openBuilder(hud) {
const g = hud.g; if (hud.menu) hud.menu.style.display = 'none';
if (!hud._crtCss) { const st = document.createElement('style'); st.textContent = CREATOR_CSS; document.head.appendChild(st); hud._crtCss = st; }
let el = document.getElementById('f1bld'); if (!el) { el = document.createElement('div'); el.id = 'f1bld'; hud.root.appendChild(el); }
el.style.display = 'flex';
const cur = g.customDef || { id: 'custom', custom: true, name: 'My Circuit', country: 'Custom', targetLen: 5000, width: 13, smooth: 12, pts: [] };
const st = { pts: cur.pts.map(p => p.slice()), name: cur.name, len: cur.targetLen, width: cur.width, hist: [] };
el.innerHTML = '<canvas width="1200" height="800"></canvas><div class="side pan"><h2>TRACK <span>BUILDER</span></h2>' +
'<div class="tips">Click to drop corners in order around the lap. Drag a dot to move it. Right-click a dot to delete it. The lap closes itself. The first dot is the start line.</div>' +
'<label>NAME</label><input type="text" id="bn" maxlength="24" value="' + st.name + '">' +
'<label>LENGTH: <b id="blv"></b></label><input type="range" id="bl" min="2500" max="7500" step="100" value="' + st.len + '">' +
'<label>TRACK WIDTH: <b id="bwv"></b></label><input type="range" id="bw" min="10" max="16" step="1" value="' + st.width + '">' +
'<div class="opts"><button id="bu">Undo</button><button id="bc">Clear</button><button id="be">Example</button></div>' +
'<div class="msg" id="bm"></div><button class="go" id="bgo" style="padding:.7em;font-size:1.1em">BUILD &amp; DRIVE</button><button id="bx">Back</button>' +
'<div class="sub">Your track stays while this tab is open. Closing the tab deletes it.</div></div>';
const cv = el.querySelector('canvas'), cx = cv.getContext('2d'); const $ = (id) => el.querySelector('#' + id);
const msg = (t, ok) => { $('bm').textContent = t; $('bm').style.color = ok ? '#2ee66b' : '#ffb020'; };
const toC = (e) => { const r = cv.getBoundingClientRect(); return [(e.clientX - r.left) / r.width * cv.width, (e.clientY - r.top) / r.height * cv.height]; };
const draw = () => {
$('blv').textContent = (st.len / 1000).toFixed(1) + ' km'; $('bwv').textContent = st.width + ' m';
cx.fillStyle = '#123018'; cx.fillRect(0, 0, cv.width, cv.height); cx.strokeStyle = 'rgba(255,255,255,0.05)'; cx.lineWidth = 1;
for (let x = 0; x < cv.width; x += 50) { cx.beginPath(); cx.moveTo(x, 0); cx.lineTo(x, cv.height); cx.stroke(); } for (let y = 0; y < cv.height; y += 50) { cx.beginPath(); cx.moveTo(0, y); cx.lineTo(cv.width, y); cx.stroke(); }
const P = st.pts;
if (P.length >= 3) {
const sp = catmullClosed(P); cx.lineJoin = 'round'; cx.lineCap = 'round';
for (const [w, c] of [[st.width * 1.7 + 8, '#d8d8d8'], [st.width * 1.7, '#3c3d42']]) { cx.strokeStyle = c; cx.lineWidth = w; cx.beginPath(); sp.forEach((p, i) => i ? cx.lineTo(p[0], p[1]) : cx.moveTo(p[0], p[1])); cx.closePath(); cx.stroke(); }
cx.setLineDash([12, 12]); cx.strokeStyle = 'rgba(255,255,255,0.5)'; cx.lineWidth = 2; cx.beginPath(); sp.forEach((p, i) => i ? cx.lineTo(p[0], p[1]) : cx.moveTo(p[0], p[1])); cx.closePath(); cx.stroke(); cx.setLineDash([]);
} else if (P.length === 2) { cx.strokeStyle = '#3c3d42'; cx.lineWidth = st.width * 1.7; cx.beginPath(); cx.moveTo(P[0][0], P[0][1]); cx.lineTo(P[1][0], P[1][1]); cx.stroke(); }
P.forEach((p, i) => { cx.fillStyle = i === 0 ? '#2ee66b' : '#e2622b'; cx.beginPath(); cx.arc(p[0], p[1], i === 0 ? 11 : 8, 0, Math.PI * 2); cx.fill(); cx.fillStyle = '#fff'; cx.font = 'bold 13px Arial'; cx.fillText(i === 0 ? 'START' : String(i + 1), p[0] + 12, p[1] - 10); });
if (P.length >= 2) { const a = P[0], b = P[1]; const ang = Math.atan2(b[1] - a[1], b[0] - a[0]); cx.save(); cx.translate(a[0], a[1]); cx.rotate(ang); cx.fillStyle = '#2ee66b'; cx.beginPath(); cx.moveTo(34, 0); cx.lineTo(20, -8); cx.lineTo(20, 8); cx.fill(); cx.restore(); }
if (!P.length) { cx.fillStyle = 'rgba(255,255,255,0.6)'; cx.font = 'bold 28px Arial'; cx.textAlign = 'center'; cx.fillText('Click to place your first corner', cv.width / 2, cv.height / 2); cx.textAlign = 'left'; }
};
let drag = -1; const hit = (q) => st.pts.findIndex(p => Math.hypot(p[0] - q[0], p[1] - q[1]) < 16);
const push = () => { st.hist.push(JSON.stringify(st.pts)); if (st.hist.length > 60) st.hist.shift(); };
cv.oncontextmenu = (e) => { e.preventDefault(); const k = hit(toC(e)); if (k >= 0) { push(); st.pts.splice(k, 1); draw(); } };
cv.onpointerdown = (e) => { if (e.button !== 0) return; const q = toC(e); const k = hit(q); push(); if (k >= 0) drag = k; else { st.pts.push(q); drag = st.pts.length - 1; } cv.setPointerCapture(e.pointerId); draw(); msg(''); };
cv.onpointermove = (e) => { if (drag < 0) return; const q = toC(e); st.pts[drag] = [clamp(q[0], 5, cv.width - 5), clamp(q[1], 5, cv.height - 5)]; draw(); };
cv.onpointerup = () => { drag = -1; };
$('bn').oninput = () => { st.name = $('bn').value || 'My Circuit'; };
$('bl').oninput = () => { st.len = +$('bl').value; draw(); }; $('bw').oninput = () => { st.width = +$('bw').value; draw(); };
$('bu').onclick = () => { if (st.hist.length) { st.pts = JSON.parse(st.hist.pop()); draw(); } };
$('bc').onclick = () => { push(); st.pts = []; draw(); msg(''); };
$('be').onclick = () => { push(); st.pts = [[250, 620], [700, 640], [880, 600], [960, 500], [900, 400], [760, 380], [700, 300], [760, 200], [900, 160], [980, 110], [880, 70], [600, 90], [420, 150], [330, 260], [380, 360], [300, 440], [200, 470], [170, 560]]; draw(); msg(''); };
$('bx').onclick = () => { el.style.display = 'none'; hud.showMenu(); };
$('bgo').onclick = () => {
const def = { id: 'custom', custom: true, name: (st.name || 'My Circuit').slice(0, 24), country: 'Custom', targetLen: st.len, width: st.width, smooth: 12, pts: st.pts.map(p => [Math.round(p[0]), Math.round(p[1])]) };
msg('Checking track...', true);
setTimeout(() => {
const r = validateCustom(def); if (r.err) { msg(r.err); return; }
g.customDef = def; try { sessionStorage.setItem('f1racer.custom', JSON.stringify(def)); } catch (e) { }
g.settings.track = 'custom'; el.style.display = 'none'; hud._goRace = true; hud.showMenu(); hud.applyTrack();
}, 30);
};
draw();
}

// =====================================================================
//  EA-STYLE EXTRAS: engineer voice, championship season, VSC, changing weather
// =====================================================================
const POINTS = [25, 18, 15, 12, 10, 8, 6, 4, 2, 1];
const CALENDAR = () => CIRCUITS.filter(c => c.id !== 'lakeside').map(c => c.id);
let CHAMP = null; try { CHAMP = JSON.parse(sessionStorage.getItem('f1racer.champ') || 'null'); } catch (e) { }
function saveChamp() { try { sessionStorage.setItem('f1racer.champ', JSON.stringify(CHAMP)); } catch (e) { } }
function newChamp() { CHAMP = { round: 0, pts: {}, teams: {} }; saveChamp(); }
function champTable(C, n) {
const rows = Object.entries(C.pts).sort((a, b) => b[1] - a[1]).slice(0, n);
if (!rows.length) return '<div class="sub">Season starts at ' + (CIRCUITS.find(c => c.id === CALENDAR()[0]) || {}).name + '. 25 points for a win.</div>';
return '<table>' + rows.map(([k, v], i) => '<tr style="' + (k === 'YOU' ? 'background:rgba(217,119,87,.3)' : '') + '"><td><b>' + (i + 1) + '</b></td><td><span style="display:inline-block;width:.3em;height:1em;background:' + ((C.teams[k] && C.teams[k].c1) || '#888') + ';margin-right:.4em;vertical-align:middle"></span>' + (k === 'YOU' ? playerFull() : k) + '</td><td>' + ((C.teams[k] && C.teams[k].name) || '') + '</td><td><b>' + v + '</b> pts</td></tr>').join('') + '</table>';
}
const Voice = {
on: false, last: 0, vol: 0.8, muted: false,
say(text, prio) {
const now = performance.now(); if (!prio && now - this.last < 4000) return; this.last = now;
if (this.radio) this.radio(String(text).replace(/\(.*?\)/g, ''));
return; // spoken TTS removed: browser voices sound robotic; radio shows as on-screen text
if (!this.on || this.muted || this.vol <= 0 || !window.speechSynthesis) return;
try {
const u = new SpeechSynthesisUtterance(String(text).replace(/\(.*?\)/g, '')); u.rate = 0.98; u.pitch = 0.85; u.volume = clamp(this.vol * 1.1, 0, 1);
const vs = speechSynthesis.getVoices(); const v = vs.find(v => /daniel/i.test(v.name) && /en-GB/i.test(v.lang)) || vs.find(v => /en-GB/i.test(v.lang) && /arthur|george|male|oliver/i.test(v.name)) || vs.find(v => /en-GB/i.test(v.lang)) || vs.find(v => /^en/i.test(v.lang)); if (v) u.voice = v;
if (prio) speechSynthesis.cancel(); speechSynthesis.speak(u);
} catch (e) { }
}
};
function sayTime(t) { const m = Math.floor(t / 60), s = t - m * 60; return (m ? m + ' ' : '') + s.toFixed(1); }

// =====================================================================
//  HOME SCREEN (Race / My Driver / Track Builder)
// =====================================================================
const HOME_CSS = '#f1home{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:1.2em;width:100%;height:100%;pointer-events:none}#f1home .logo{font-size:4.2em;font-weight:900;font-style:italic;letter-spacing:.02em;margin:0;text-shadow:0 4px 18px rgba(0,0,0,.6)}#f1home .logo span{color:#e2622b}#f1home .tag{opacity:.85;font-weight:700;letter-spacing:.2em;font-size:.95em;text-shadow:0 2px 8px #000}#f1home .cards{display:flex;gap:1.1em;flex-wrap:wrap;justify-content:center;pointer-events:auto}#f1home .hcard{width:16em;min-height:13em;text-align:left;display:flex;flex-direction:column;justify-content:flex-end;gap:.35em;padding:1.1em 1.2em;border-radius:.7em;border:none;border-top:.4em solid var(--c);background:linear-gradient(160deg,rgba(30,31,38,.92),rgba(10,10,14,.92));color:#fff;cursor:pointer;box-shadow:0 8px 30px rgba(0,0,0,.45);transition:transform .15s,box-shadow .15s;font:inherit}#f1home .hcard:hover{transform:translateY(-.35em);box-shadow:0 14px 36px rgba(0,0,0,.6)}#f1home .hcard .ic{font-size:2.6em;margin-bottom:auto}#f1home .hcard .t{font-size:1.6em;font-weight:900;letter-spacing:.04em}#f1home .hcard .t:after{content:" ▶";color:var(--c);font-size:.7em}#f1home .hcard .s{opacity:.75;font-size:.9em;line-height:1.4}#f1home .foot{opacity:.6;font-size:.8em;text-shadow:0 1px 4px #000}';
function renderHome(hud) {
const g = hud.g; hud.page = 'home';
if (!hud._homeCss) { const st = document.createElement('style'); st.textContent = HOME_CSS; document.head.appendChild(st); hud._homeCss = st; }
const card = (id, icon, title, sub, col) => '<button class="hcard" id="' + id + '" style="--c:' + col + '"><div class="ic">' + icon + '</div><div class="t">' + title + '</div><div class="s">' + sub + '</div></button>';
hud.menu.innerHTML = '<div id="f1home"><h1 class="logo">F1 <span>RACER</span></h1><div class="tag">24 CIRCUITS &middot; WEATHER &middot; NIGHT RACES &middot; PIT STOPS</div><div class="cards">' +
card('hRace', '&#127937;', 'RACE', 'Grand Prix, Time Trial, Practice and a full Championship season', '#e2622b') +
card('hDrv', '&#129489;', 'MY DRIVER', '<b>' + playerFull() + ' #' + PROFILE.num + '</b><br>Helmet, race suit, gloves and team livery', PROFILE.h1) +
card('hPad', '&#128240;', 'PADDOCK', 'News, drivers and teams, and the championship table', '#e10600') +
card('hBld', '&#9999;&#65039;', 'TRACK BUILDER', (g.customDef ? 'Your track: <b>' + g.customDef.name + '</b>' : 'Draw your own circuit') + '<br>Then race it straight away', '#2ee66b') +
'</div>' + soundRow(g) + '<div class="foot">Your driver and tracks are kept while this tab is open.</div></div>';
bindSoundRow(hud.menu, g);
hud.menu.querySelector('#hRace').onclick = () => { hud.page = 'race'; hud.renderMenu(); };
hud.menu.querySelector('#hDrv').onclick = () => openCreator(hud);
hud.menu.querySelector('#hBld').onclick = () => openBuilder(hud);
hud.menu.querySelector('#hPad').onclick = () => renderPaddock(hud);
}

function soundRow(g) { const s = g.settings; return '<div class="sndrow" style="display:flex;align-items:center;gap:.6em;pointer-events:auto;background:rgba(12,12,16,.8);padding:.45em .8em;border-radius:.5em"><span>&#128266; Sound</span><input id="f1hvol" type="range" min="0" max="100" value="' + (s.volume == null ? 80 : s.volume) + '" style="width:10em;accent-color:#e2622b"><button id="f1hmute">' + (s.muted ? 'Sound: OFF' : 'Sound: ON') + '</button><span class="sub" style="margin:0">N = mute</span></div>'; }
function bindSoundRow(root, g) { const sl = root.querySelector('#f1hvol'), mb = root.querySelector('#f1hmute'); if (sl) sl.oninput = () => { g.audio.start(); g.setSound(+sl.value, false); }; if (mb) mb.onclick = () => { g.audio.start(); g.setSound(null, !g.settings.muted); }; }

// TEAM RADIO caption (shown for every engineer message, with a radio click)
function installRadio(game) {
Voice.radio = (text) => {
const hud = game.hud; if (!hud || game.state === 'menu') return; bcEl(hud);
let el = document.getElementById('f1radio'); if (!el) { el = document.createElement('div'); el.id = 'f1radio'; el.style.cssText = 'position:absolute;left:50%;top:7.5em;transform:translateX(-50%);display:flex;align-items:stretch;background:#15151ef2;border-radius:.35em;overflow:hidden;box-shadow:0 6px 24px rgba(0,0,0,.5);pointer-events:none;max-width:34em;font-family:"Titillium Web",Arial,sans-serif'; hud.root.appendChild(el); }
const tm = game.playerTeam || TEAMS[0];
el.innerHTML = '<div style="background:' + tm.c1 + ';padding:.4em .7em;font-weight:900;font-size:.8em;letter-spacing:.12em;display:flex;align-items:center">&#128251; TEAM RADIO</div><div style="padding:.45em .9em"><div style="font-size:.75em;opacity:.7;font-weight:700;letter-spacing:.08em">' + playerCode() + ' &middot; RACE ENGINEER</div><div style="font-weight:700">&ldquo;' + text + '&rdquo;</div></div>';
el.style.display = 'flex'; clearTimeout(el._t); el._t = setTimeout(() => { el.style.display = 'none'; }, 4200);
const a = game.audio; if (a && a.ctx && !a.muted && a.crack) { const t = a.ctx.currentTime; a.crack.gain.cancelScheduledValues(t); a.crack.gain.setValueAtTime(0.05, t); a.crack.gain.setTargetAtTime(0, t + 0.04, 0.03); }
};
}


// =====================================================================
//  BROADCAST PRESENTATION: GP intro, starting grid, lower thirds, paddock news
// =====================================================================
const GP = {
lakeside: ['Lakeside Test Session', 'FIC', '&#127937;', 21], melbourne: ['Australian Grand Prix', 'AUS', '&#127462;&#127482;', 22], shanghai: ['Chinese Grand Prix', 'CHN', '&#127464;&#127475;', 19],
suzuka: ['Japanese Grand Prix', 'JPN', '&#127471;&#127477;', 18], bahrain: ['Bahrain Grand Prix', 'BHR', '&#127463;&#127469;', 27], jeddah: ['Saudi Arabian Grand Prix', 'KSA', '&#127480;&#127462;', 29],
miami: ['Miami Grand Prix', 'USA', '&#127482;&#127480;', 30], montreal: ['Canadian Grand Prix', 'CAN', '&#127464;&#127462;', 21], monaco: ['Monaco Grand Prix', 'MON', '&#127474;&#127464;', 24],
barcelona: ['Barcelona-Catalunya Grand Prix', 'ESP', '&#127466;&#127480;', 27], redbullring: ['Austrian Grand Prix', 'AUT', '&#127462;&#127481;', 25], silverstone: ['British Grand Prix', 'GBR', '&#127468;&#127463;', 19],
spa: ['Belgian Grand Prix', 'BEL', '&#127463;&#127466;', 17], hungaroring: ['Hungarian Grand Prix', 'HUN', '&#127469;&#127482;', 31], zandvoort: ['Dutch Grand Prix', 'NED', '&#127475;&#127473;', 20],
monza: ['Italian Grand Prix', 'ITA', '&#127470;&#127481;', 28], madrid: ['Spanish Grand Prix', 'ESP', '&#127466;&#127480;', 30], baku: ['Azerbaijan Grand Prix', 'AZE', '&#127462;&#127487;', 25],
singapore: ['Singapore Grand Prix', 'SGP', '&#127480;&#127468;', 30], cota: ['United States Grand Prix', 'USA', '&#127482;&#127480;', 26], mexico: ['Mexico City Grand Prix', 'MEX', '&#127474;&#127485;', 22],
interlagos: ['Sao Paulo Grand Prix', 'BRA', '&#127463;&#127479;', 25], lasvegas: ['Las Vegas Grand Prix', 'USA', '&#127482;&#127480;', 14], lusail: ['Qatar Grand Prix', 'QAT', '&#127478;&#127462;', 26],
yasmarina: ['Abu Dhabi Grand Prix', 'UAE', '&#127462;&#127466;', 27], custom: ['Custom Grand Prix', 'YOU', '&#9999;&#65039;', 22], random: ['Mystery Grand Prix', '???', '&#127937;', 22]
};
const AI_NAT = { 'L. Hartmann': ['GER', '&#127465;&#127466;'], 'K. Sato': ['JPN', '&#127471;&#127477;'], 'D. Moreau': ['FRA', '&#127467;&#127479;'], 'R. Alvarez': ['MEX', '&#127474;&#127485;'], 'T. Lindqvist': ['SWE', '&#127480;&#127466;'], 'J. Okafor': ['GBR', '&#127468;&#127463;'], 'P. Novak': ['CZE', '&#127464;&#127487;'], 'S. Brennan': ['IRL', '&#127470;&#127466;'], 'E. Duval': ['BEL', '&#127463;&#127466;'] };
function gpOf(g) { const id = g.settings.track; return GP[id] || GP.random; }
function roundOf(g) { const k = CALENDAR().indexOf(g.settings.track); return k >= 0 ? k + 1 : null; }
const BC_CSS = '#f1bc{position:absolute;inset:0;pointer-events:none;font-family:"Titillium Web",Arial,sans-serif}' +
'#f1bc .title{position:absolute;left:50%;bottom:12%;transform:translateX(-50%);min-width:30em;background:linear-gradient(90deg,#15151e,#1f1f2b);border-left:.5em solid #e10600;border-radius:.3em;padding:.8em 1.4em;box-shadow:0 10px 40px rgba(0,0,0,.6);animation:bcIn .5s ease-out}' +
'#f1bc .title .rd{font-size:.85em;letter-spacing:.25em;color:#e10600;font-weight:800}#f1bc .title .gp{font-size:2.4em;font-weight:900;text-transform:uppercase;line-height:1.05;margin:.1em 0}#f1bc .title .info{display:flex;gap:1.4em;opacity:.85;font-weight:600;margin-top:.3em}' +
'#f1bc .grid{position:absolute;right:3%;top:50%;transform:translateY(-50%);width:24em;background:#15151ef2;border-radius:.4em;overflow:hidden;box-shadow:0 10px 40px rgba(0,0,0,.6);animation:bcIn .5s ease-out}#f1bc .grid h3{margin:0;padding:.55em .9em;background:#e10600;letter-spacing:.2em;font-size:.95em}#f1bc .grid .r{display:flex;align-items:center;gap:.6em;padding:.32em .9em;border-bottom:1px solid #26263a}#f1bc .grid .r.me{background:rgba(226,98,43,.35)}#f1bc .grid .p{width:1.6em;font-weight:900;text-align:right}#f1bc .grid .b{width:.3em;height:1.2em;border-radius:.1em}#f1bc .grid .n{flex:1;font-weight:700}#f1bc .grid .t{opacity:.7;font-size:.85em}' +
'#f1bc .card{position:absolute;left:4%;bottom:14%;display:flex;align-items:stretch;background:#15151ef2;border-radius:.4em;overflow:hidden;box-shadow:0 10px 40px rgba(0,0,0,.6);animation:bcIn .5s ease-out}#f1bc .card .num{font-size:3em;font-weight:900;padding:.1em .45em;display:flex;align-items:center}#f1bc .card .tx{padding:.6em 1.1em}#f1bc .card .nm{font-size:1.7em;font-weight:900;text-transform:uppercase}' +
'#f1bc .skip{position:absolute;right:1.2em;bottom:1.2em;pointer-events:auto;background:#15151ecc;border:1px solid #444;color:#fff;border-radius:.4em;padding:.5em 1em;font:inherit;font-weight:700;cursor:pointer}' +
'#f1lt{position:absolute;left:.8em;bottom:10.5em;display:flex;align-items:stretch;background:#15151ef0;border-radius:.3em;overflow:hidden;box-shadow:0 6px 24px rgba(0,0,0,.5);animation:bcIn .35s ease-out;pointer-events:none;max-width:26em}#f1lt .s{width:.45em}#f1lt .tx{padding:.45em .9em}#f1lt .h{font-weight:900;letter-spacing:.12em;font-size:.95em}#f1lt .d{opacity:.85;font-size:.9em;margin-top:.1em}' +
'@keyframes bcIn{from{opacity:0;transform:translate(var(--tx,0),12px)}to{opacity:1}}' +
'#f1tower .th{padding:.25em .6em .35em;font-weight:900;letter-spacing:.1em;font-size:.85em;border-bottom:2px solid #e10600;margin-bottom:.15em;display:flex;justify-content:space-between}#f1tower .ty{display:inline-block;width:1.15em;height:1.15em;line-height:1em;border-radius:50%;border:.15em solid;font-size:.7em;font-weight:900;text-align:center;box-sizing:border-box}#f1tower .fl{color:#b36bff}';
function bcEl(hud) { if (!hud._bcCss) { const st = document.createElement('style'); st.textContent = BC_CSS; document.head.appendChild(st); hud._bcCss = st; } let el = document.getElementById('f1bc'); if (!el) { el = document.createElement('div'); el.id = 'f1bc'; hud.root.appendChild(el); } return el; }
function lowerThird(hud, head, desc, col, secs) {
bcEl(hud); let el = document.getElementById('f1lt'); if (el) el.remove(); el = document.createElement('div'); el.id = 'f1lt'; el.innerHTML = '<div class="s" style="background:' + (col || '#e10600') + '"></div><div class="tx"><div class="h">' + head + '</div><div class="d">' + (desc || '') + '</div></div>'; hud.root.appendChild(el);
clearTimeout(hud._ltT); hud._ltT = setTimeout(() => { if (el.parentNode) el.remove(); }, (secs || 3.5) * 1000);
}
function gridHtml(g) {
const st = g.standings(); let rows = '';
st.forEach((x, k) => { const c = x.car; const tm = c.isPlayer ? (g.playerTeam || TEAMS[0]) : c.team; rows += '<div class="r' + (c.isPlayer ? ' me' : '') + '"><span class="p">' + (k + 1) + '</span><span class="b" style="background:' + tm.c1 + '"></span><span class="n">' + (c.isPlayer ? playerFull() : c.name) + '</span><span class="t">' + tm.name + '</span></div>'; });
return '<div class="grid"><h3>STARTING GRID</h3>' + rows + '</div>';
}
function titleHtml(g) {
const gp = gpOf(g), td = g.td, rd = roundOf(g), W = g.weather || { tod: 'day', cond: 'sun' };
const temp = gp[3] - (W.cond === 'rain' ? 6 : W.cond === 'cloud' ? 3 : 0) - (W.tod === 'night' ? 4 : 0);
const wi = { sun: '&#9728;&#65039;', cloud: '&#9729;&#65039;', rain: '&#127783;&#65039;' }[W.cond];
return '<div class="title"><div class="rd">' + (rd ? 'ROUND ' + rd + ' OF ' + CALENDAR().length : 'GRAND PRIX') + ' &middot; 2026 SEASON</div><div class="gp">' + gp[2] + ' ' + gp[0] + '</div><div class="info"><span>' + td.name + '</span><span>' + (td.length / 1000).toFixed(3) + ' km</span><span>' + td.corners.length + ' turns</span><span>' + g.settings.laps + ' laps</span><span>' + wi + ' ' + temp + '&deg;C &middot; track ' + (temp + (W.cond === 'sun' && W.tod === 'day' ? 14 : 5)) + '&deg;C</span></div></div>';
}
function playerCardHtml(g) {
const tm = g.playerTeam || TEAMS[0]; const k = g.standings().findIndex(x => x.car.isPlayer);
return '<div class="card"><div class="num" style="background:' + tm.c1 + '">' + PROFILE.num + '</div><div class="tx"><div class="sub" style="margin:0;opacity:.75">' + PROFILE.nation + ' &middot; ' + tm.name + '</div><div class="nm">' + PROFILE.first + ' ' + PROFILE.last + '</div><div style="opacity:.85">Starts <b>P' + (k + 1) + '</b> on ' + COMPOUNDS[g.compound].name.toLowerCase() + ' tyres</div></div></div>';
}

// ---------------------------------------------------------- paddock page (news, drivers, standings)
let LAST_RACE = null;
function newsItems(g) {
const items = []; const cal = CALENDAR(); const gpN = (id) => (GP[id] || GP.random)[0];
const nm = (k) => k === 'YOU' ? playerFull() : k; const tm = TEAMS.find(t => t.short === PROFILE.team) || TEAMS[0];
const lr = (CHAMP && CHAMP.last) || LAST_RACE;
if (lr) {
items.push(['RACE', nm(lr.winner) + ' wins the ' + gpN(lr.id) + '!', 'Podium: ' + nm(lr.winner) + ', ' + nm(lr.p2) + ' and ' + nm(lr.p3) + '.', 'Just now']);
if (lr.you === 1) items.push(['DRIVERS', playerFull() + ': "I gave it everything today"', 'A dominant drive for ' + tm.name + ' and their #' + PROFILE.num + '.', '5m ago']);
else if (lr.you && lr.you <= 3) items.push(['DRIVERS', playerFull() + ' celebrates a podium in ' + gpN(lr.id).replace(' Grand Prix', ''), 'P' + lr.you + ' for the ' + tm.name + ' driver.', '12m ago']);
else if (lr.you) items.push(['DRIVERS', playerFull() + ' finishes P' + lr.you, '"We will come back stronger," says the ' + tm.name + ' driver.', '20m ago']);
}
if (CHAMP && CHAMP.round > 0) {
const st = Object.entries(CHAMP.pts).sort((a, b) => b[1] - a[1]);
if (st.length > 1) items.push(['CHAMPIONSHIP', nm(st[0][0]) + ' leads the title race', nm(st[0][0]) + ' has ' + st[0][1] + ' points, ' + (st[0][1] - st[1][1]) + ' ahead of ' + nm(st[1][0]) + '.', '1h ago']);
const next = cal[CHAMP.round]; if (next) items.push(['PREVIEW', 'Next up: the ' + gpN(next), 'Round ' + (CHAMP.round + 1) + ' of ' + cal.length + '. ' + ((THEMES[next] || {}).rain > 0.35 ? 'Rain is in the forecast.' : (THEMES[next] || {}).time === 'night' ? 'A night race under the lights.' : 'Dry weather expected.'), '2h ago']);
} else {
items.push(['SEASON', 'The 2026 season opens at Albert Park', '24 races, from Melbourne to Abu Dhabi. Turn on Championship in Race to take part.', '3h ago']);
items.push(['TRANSFER', playerFull() + ' joins ' + tm.name, 'The team confirms #' + PROFILE.num + ' for the full season.', '6h ago']);
}
items.push(['TECH', 'Teams bring new floors and front wings', 'Upgrades focus on cornering grip and tyre life.', '8h ago']);
items.push(['MONACO', 'Qualifying is everything in Monaco', 'With barely any room to pass, track position is king around the harbour.', '1d ago']);
items.push(['WEATHER', 'Spa and Silverstone: bring the inters', 'Belgian and British rounds have the highest chance of rain this season.', '2d ago']);
return items;
}
function renderPaddock(hud) {
const g = hud.g; hud.page = 'paddock'; bcEl(hud);
const tagCol = { RACE: '#e10600', DRIVERS: '#e2622b', CHAMPIONSHIP: '#ffd400', PREVIEW: '#2ee66b', SEASON: '#3f8cff', TRANSFER: '#b36bff', TECH: '#00a19c', MONACO: '#e10600', WEATHER: '#5fb3ff' };
const news = newsItems(g).map(([t, h, d, ago]) => '<div style="padding:.6em 0;border-bottom:1px solid #2a2a36"><span style="font-size:.75em;font-weight:900;letter-spacing:.15em;color:' + (tagCol[t] || '#aaa') + '">' + t + '</span> <span class="sub" style="margin:0;font-size:.75em">' + ago + '</span><div style="font-weight:800;font-size:1.1em">' + h + '</div><div class="sub" style="margin:.1em 0 0">' + d + '</div></div>').join('');
const pts = (k) => CHAMP && CHAMP.pts[k] != null ? CHAMP.pts[k] + ' pts' : '0 pts';
const ptm = TEAMS.find(t => t.short === PROFILE.team) || TEAMS[0];
const drivers = [{ nm: playerFull(), num: PROFILE.num, flag: PROFILE.nation, tm: ptm, key: 'YOU' }].concat(TEAMS.slice(1).map(t => ({ nm: t.driver, num: t.num, flag: (AI_NAT[t.driver] || ['', ''])[1] + ' ' + (AI_NAT[t.driver] || [''])[0], tm: t, key: t.driver })));
const dcards = drivers.map(d => '<div style="display:flex;align-items:center;gap:.6em;background:#1b1c25;border-radius:.4em;overflow:hidden"><div style="background:' + d.tm.c1 + ';width:2.6em;align-self:stretch;display:flex;align-items:center;justify-content:center;font-weight:900;font-size:1.2em;text-shadow:0 1px 3px #000">' + d.num + '</div><div style="padding:.35em 0;flex:1"><div style="font-weight:800">' + d.nm + (d.key === 'YOU' ? ' <span style="color:#e2622b">(you)</span>' : '') + '</div><div class="sub" style="margin:0;font-size:.8em">' + d.flag + ' &middot; ' + d.tm.name + '</div></div><div style="padding-right:.7em;font-weight:800">' + pts(d.key) + '</div></div>').join('');
hud.menu.innerHTML = '<div class="card pan" style="width:min(60em,94vw);max-height:92vh;overflow:auto"><div class="opts"><button id="f1pdh">&#9664; HOME</button></div><h1 style="margin:.3em 0">PADDOCK <span>NEWS</span></h1>' +
'<div style="display:flex;gap:1.2em;flex-wrap:wrap"><div style="flex:1.2;min-width:18em"><h3>LATEST</h3>' + news + '</div><div style="flex:1;min-width:16em"><h3>DRIVERS &amp; TEAMS</h3><div style="display:flex;flex-direction:column;gap:.35em">' + dcards + '</div>' +
(CHAMP && CHAMP.round > 0 ? '<h3 style="margin-top:1em">CHAMPIONSHIP</h3>' + champTable(CHAMP, 10) : '') + '</div></div></div>';
hud.menu.querySelector('#f1pdh').onclick = () => renderHome(hud);
}

// =====================================================================
//  REAL WORLD: OpenStreetMap buildings, woods, water + real terrain heights
//  (data baked per circuit into osm-<id>.json assets: OpenStreetMap contributors / OpenMapTiles,
//   terrain from the AWS Terrain Tiles; projected in the same frame as the track outline)
// =====================================================================
let BLD_HOOK = null; // set while scenery is built: every box building registers as an occluder
function osmData(td) {
const id = td && td.def && td.def.id; if (!id || td.def.custom) return null;
const app = pc.Application.getApplication(); if (!app) return null;
const a = app.assets.find('osm-' + id + '.json', 'json');
return a && a.resource && a.resource.grid ? a.resource : null;
}
function demAt(OD, x, z) { // x,z in the raw (unscaled) frame; metres relative to the start line
const G = OD.grid; let gx = (x - G.x0) / G.cell, gz = (z - G.z0) / G.cell;
gx = Math.max(0, Math.min(G.nx - 1.001, gx)); gz = Math.max(0, Math.min(G.nz - 1.001, gz));
const ix = Math.floor(gx), iz = Math.floor(gz), fx = gx - ix, fz = gz - iz, d = G.d, n = G.nx, i0 = iz * n + ix;
return ((d[i0] * (1 - fx) + d[i0 + 1] * fx) * (1 - fz) + (d[i0 + n] * (1 - fx) + d[i0 + n + 1] * fx) * fz) / 10;
}
// ear clipping for simple polygons (pts: [[x,z],...]) -> triangle index triples
function earcut2(pts) {
const n = pts.length; if (n < 3) return [];
let A = 0; for (let i = 0; i < n; i++) { const p = pts[i], q = pts[(i + 1) % n]; A += p[0] * q[1] - q[0] * p[1]; }
const V = []; for (let i = 0; i < n; i++) V.push(A > 0 ? i : n - 1 - i);
const out = []; const cross = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const inside = (p, a, b, c) => cross(a, b, p) >= 0 && cross(b, c, p) >= 0 && cross(c, a, p) >= 0;
let guard = 0;
while (V.length > 3 && guard++ < n * n) {
let cut = false;
for (let i = 0; i < V.length; i++) {
const ia = V[(i + V.length - 1) % V.length], ib = V[i], ic = V[(i + 1) % V.length];
const a = pts[ia], b = pts[ib], c = pts[ic];
if (cross(a, b, c) <= 1e-9) continue;
let ok = true;
for (const j of V) { if (j === ia || j === ib || j === ic) continue; if (inside(pts[j], a, b, c)) { ok = false; break; } }
if (!ok) continue;
out.push(ia, ib, ic); V.splice(i, 1); cut = true; break;
}
if (!cut) break;
}
if (V.length === 3) out.push(V[0], V[1], V[2]);
else if (V.length > 3) for (let i = 1; i < V.length - 1; i++) out.push(V[0], V[i], V[i + 1]); // fallback fan
return out;
}
const _colCtx = (() => { try { return document.createElement('canvas').getContext('2d'); } catch (e) { return null; } })();
function parseColour(s) {
if (!s || !_colCtx) return null;
_colCtx.fillStyle = '#000'; _colCtx.fillStyle = String(s).trim();
const v = _colCtx.fillStyle; if (!/^#[0-9a-f]{6}$/i.test(v)) return null;
return [parseInt(v.slice(1, 3), 16), parseInt(v.slice(3, 5), 16), parseInt(v.slice(5, 7), 16)];
}
function pointInPoly(x, z, P) {
let c = false; for (let i = 0, j = P.length - 1; i < P.length; j = i++) {
const a = P[i], b = P[j];
if (((a[1] > z) !== (b[1] > z)) && (x < (b[0] - a[0]) * (z - a[1]) / (b[1] - a[1] + 1e-12) + a[0])) c = !c;
}
return c;
}
// occluders (building blocks) used to keep TV cameras from looking through walls
function addOccluder(td, pts, y0, y1) {
if (!td.occ) { td.occ = []; td.occGrid = new SpatialGrid(60); }
let mnx = 1e9, mxx = -1e9, mnz = 1e9, mxz = -1e9; for (const p of pts) { mnx = Math.min(mnx, p[0]); mxx = Math.max(mxx, p[0]); mnz = Math.min(mnz, p[1]); mxz = Math.max(mxz, p[1]); }
const o = { pts, y0, y1, mnx, mxx, mnz, mxz }; const k = td.occ.length; td.occ.push(o);
for (let x = Math.floor(mnx / 60); x <= Math.floor(mxx / 60); x++) for (let z = Math.floor(mnz / 60); z <= Math.floor(mxz / 60); z++) {
const key = x + ',' + z; let a = td.occGrid.map.get(key); if (!a) td.occGrid.map.set(key, a = []); a.push(k);
}
}
function segHitsOcc(td, ax, ay, az, bx, by, bz) {
if (!td.occ) return false;
const L = Math.hypot(bx - ax, bz - az), steps = Math.max(2, Math.ceil(L / 4));
for (let s = 1; s < steps; s++) {
const t = s / steps, x = ax + (bx - ax) * t, z = az + (bz - az) * t, y = ay + (by - ay) * t;
const cell = td.occGrid.map.get(Math.floor(x / 60) + ',' + Math.floor(z / 60)); if (!cell) continue;
for (const k of cell) {
const o = td.occ[k]; if (x < o.mnx || x > o.mxx || z < o.mnz || z > o.mxz) continue;
if (y > o.y1 || y < o.y0 - 2) continue;
if (pointInPoly(x, z, o.pts)) return true;
}
}
return false;
}
function occAt(td, x, z, maxK) {
if (!td.occ) return false; const cell = td.occGrid.map.get(Math.floor(x / 60) + ',' + Math.floor(z / 60)); if (!cell) return false;
for (const k of cell) { if (maxK != null && k >= maxK) continue; const o = td.occ[k]; if (x >= o.mnx && x <= o.mxx && z >= o.mnz && z <= o.mxz && pointInPoly(x, z, o.pts)) return true; }
return false;
}
// TV cameras: pick spots beside the track with a clear view of a stretch of road
function placeTvCams(game, td) {
const cams = [], camFor = new Int16Array(td.N).fill(-1);
const step = Math.max(10, Math.round(110 / td.ds));
for (let i = 0; i < td.N; i += step) {
let best = null, bestScore = -1;
for (const side of [1, -1]) for (const extra of [7, 14, 24]) for (const dh of [6, 10]) {
const s = side > 0 ? 0 : 1, off = side * (td.wallOff[s][i] + extra);
const p = td.pointAt(i, off), y = Math.max(hAt(p[0], p[1]) + dh, (td.h ? td.h[i] : 0) + dh + 2); // on a raised platform, above the catch fences
if (segHitsOcc(td, p[0], y - dh + 0.5, p[1], p[0], y, p[1])) continue; // inside a building
let score = 0;
for (let k = -Math.round(90 / td.ds); k <= Math.round(90 / td.ds); k += 3) {
const j = td.idx(i + k), c = td.c[j], cy = (td.h ? td.h[j] : 0) + 0.8;
if (!segHitsOcc(td, p[0], y, p[1], c[0], cy, c[1])) score++;
}
score -= extra * 0.05;
if (score > bestScore) { bestScore = score; best = new pc.Vec3(p[0], y, p[1]); }
}
if (best && bestScore > 4) cams.push(best);
}
// for every bit of track remember the nearest camera that can actually see it
for (let j = 0; j < td.N; j += 2) {
const c = td.c[j], cy = (td.h ? td.h[j] : 0) + 0.8; let bi = -1, bd = 1e9;
for (let k = 0; k < cams.length; k++) {
const q = cams[k], d = Math.hypot(q.x - c[0], q.z - c[1]); if (d > 260 || d >= bd) continue;
if (segHitsOcc(td, q.x, q.y, q.z, c[0], cy, c[1])) continue;
bd = d; bi = k;
}
camFor[j] = bi; if (j + 1 < td.N) camFor[j + 1] = bi;
}
game.tvCams = cams; game.tvCamFor = camFor;
}

// builds the real buildings, woods, lakes and coastline for a circuit; returns true when done
function buildOSMWorld(app, td, theme, root, out) {
const OD = osmData(td); if (!OD) return false;
const sc = td._sc || 1, r = mulberry32(td.N * 13 + 5);
const tgrid = new SpatialGrid(30); for (let i = 0; i < td.N; i++) tgrid.add(td.c[i][0], td.c[i][1], i);
const near = (x, z) => { let bi = -1, bd = 1e9; for (const j of tgrid.near(x, z)) { const c = td.c[j], d = (c[0] - x) * (c[0] - x) + (c[1] - z) * (c[1] - z); if (d < bd) { bd = d; bi = j; } } return bi; };
const stands = td.stands || [];
const blocked = (x, z, extra) => { // inside the barriers, the pit complex or a grandstand
const j = near(x, z); if (j < 0) return false;
const c = td.c[j], n = td.n[j], lat = (x - c[0]) * n[0] + (z - c[1]) * n[1], s = lat > 0 ? 0 : 1, al = Math.abs(lat);
if (al < td.wallOff[s][j] + 1.2 + (extra || 0)) return true;
if (td.pitLat && !isNaN(td.pitLat[j]) && Math.sign(lat) === Math.sign(td.pitLat[j]) && al < Math.abs(td.pitLat[j]) + 34) return true;
for (const st of stands) if (td.fwd(st.from, j) <= td.fwd(st.from, st.to) + 6 && Math.sign(lat) === st.side && al < td.wallOff[s][j] + 27) return true;
return false;
};
const city = !!td.def.street || (theme.city || 0) >= 0.5, med = theme.style === 'med', tall = theme.tall || 1, desert = /^(bahrain|lusail|yasmarina|jeddah|lasvegas)$/.test(td.def.id);
const PAL_S = [[214, 200, 176], [200, 190, 172], [226, 218, 200], [188, 176, 160], [234, 228, 214], [176, 170, 164], [222, 210, 190]];
const PAL_D = [[236, 230, 216], [226, 214, 190], [244, 242, 236], [214, 200, 174], [232, 224, 206]];
const DEF_COL = /^#?(e5dfd8|dfdbd7|d9d0c9|f2eae2)$/i;
const PAL_G = [[214, 216, 220], [196, 204, 212], [170, 186, 202], [228, 226, 220], [150, 166, 182], [206, 200, 190]];
const PAL_M = [[240, 226, 196], [232, 204, 160], [236, 190, 160], [245, 238, 224], [226, 178, 130], [238, 214, 172], [216, 160, 128], [250, 244, 232]];
const PAL_I = [[200, 202, 204], [184, 190, 196], [214, 208, 196], [160, 172, 184], [222, 222, 218]];
const gMB = new MB(), mMB = new MB(), iMB = new MB(), roofMB = new MB(), det = new MB();
for (const m of [gMB, mMB, iMB, roofMB, det]) m.noHF = true;
try { out.tunnels = buildTunnelsBridges(app, td, root, OD); } catch (e) { console.warn('tunnels', e); }
if (td.def.street) { try { buildSidewalks(app, td, root); } catch (e) { console.warn('sidewalks', e); } }
{ const FT_ = featData(td); if (FT_ && FT_.stands && FT_.stands.length) { try { { const rp = buildRealStands(app, td, root, FT_, blocked); td.realStandPolys = rp; out.realStands = rp.length; } } catch (e) { console.warn('stands', e); } }
if (FT_ && FT_.parking) { try { out.parking = buildParking(app, td, root, FT_, blocked); } catch (e) { console.warn('parking', e); } }
if (FT_ && FT_.towers) { try { out.towers = buildPointTowers(app, td, root, FT_, blocked); } catch (e) { console.warn('towers', e); } } }
let nb = 0, nDrop = 0; const nLand = td.occ ? td.occ.length : 0; const kept = [];
LANDMARK_MB.sph = new MB(); LANDMARK_MB.tow = new MB(); LANDMARK_MB.sph.noHF = LANDMARK_MB.tow.noHF = true;
// observation wheels drawn in the map as a row of thin vertical slices: find them and build a real wheel
const skipB = new Set(); try {
const sl = []; for (const B of OD.b) { if (!(B.h > 40) || (!(B.m > 8) && !(B.h > 100))) continue; let sx = 0, sz = 0, mx = 1e9, Mx = -1e9, mz = 1e9, Mz = -1e9; const n = B.p.length / 2; for (let i = 0; i < B.p.length; i += 2) { const x = B.p[i] * 0.5 * sc, z = B.p[i + 1] * 0.5 * sc; sx += x; sz += z; mx = Math.min(mx, x); Mx = Math.max(Mx, x); mz = Math.min(mz, z); Mz = Math.max(Mz, z); } if (Mx - mx > 16 || Mz - mz > 16) continue; sl.push({ B, x: sx / n, z: sz / n, m: B.m, h: B.h, c: -1 }); }
for (let k = 0; k < sl.length; k++) { if (sl[k].c >= 0) continue; const q = [k]; sl[k].c = k; for (let a = 0; a < q.length; a++) for (let j = 0; j < sl.length; j++) if (sl[j].c < 0 && Math.hypot(sl[j].x - sl[q[a]].x, sl[j].z - sl[q[a]].z) < 14) { sl[j].c = k; q.push(j); }
if (q.length < 10) continue; const G = q.map(i => sl[i]); let lo = 1e9, hi = -1e9, ea = null, eb = null, dmax = 0; G.forEach(o => { lo = Math.min(lo, o.m); hi = Math.max(hi, o.h); }); for (const o of G) for (const p of G) { const d = Math.hypot(o.x - p.x, o.z - p.z); if (d > dmax) { dmax = d; ea = o; eb = p; } }
const span = hi - lo; if (dmax < 50 || span / dmax < 0.7 || span / dmax > 1.5) continue;
const cx = (ea.x + eb.x) / 2, cz = (ea.z + eb.z) / 2, ux = (eb.x - ea.x) / dmax, uz = (eb.z - ea.z) / dmax, R = Math.max(span, dmax) / 2;
const g0 = hfSample(HF_BUILD, cx, cz); buildObsWheel(det, cx, g0 + lo + (span / 2 - R) - 8, cz, ux, uz, R); G.forEach(o => skipB.add(o.B)); out.wheels = (out.wheels || 0) + 1; }
} catch (e) { console.warn('wheel', e); }
try { const FTs = featData(td); if (FTs) out.stadiums = buildStadiums(app, td, root, FTs, OD, skipB); } catch (e) { console.warn('stadiums', e); }
// buildings with no height in the map take the typical height of their mapped neighbours (no made-up towers in parks)
const KH = new SpatialGrid(120); for (const B of OD.b) { if (!B.h || B.m) continue; let sx = 0, sz = 0; const n = B.p.length / 2; for (let i = 0; i < B.p.length; i += 2) { sx += B.p[i]; sz += B.p[i + 1]; } KH.add(sx / n * 0.5 * sc, sz / n * 0.5 * sc, B.h); }
const nbH = (x, z) => { const hs = KH.near(x, z); if (hs.length < 3) return 0; hs.sort((a, b) => a - b); return hs[Math.floor(hs.length / 2)]; };
for (const B of OD.b) {
if (skipB.has(B)) continue;
const P = []; for (let i = 0; i < B.p.length; i += 2) P.push([B.p[i] * 0.5 * sc, B.p[i + 1] * 0.5 * sc]);
if (P.length < 3) continue;
// keep the road, pit lane and grandstands clear (parts lifted high above the ground, like bridges over the track, may span it)
let bad = false; const lifted = (B.m || 0) >= 5;
for (let i = 0; i < P.length && !bad && !lifted; i++) {
const a = P[i], b = P[(i + 1) % P.length], L = Math.hypot(b[0] - a[0], b[1] - a[1]), ns = Math.max(1, Math.ceil(L / 5));
for (let k = 0; k < ns; k++) if (blocked(a[0] + (b[0] - a[0]) * k / ns, a[1] + (b[1] - a[1]) * k / ns)) { bad = true; break; }
}
if (!bad) { let mx = 0, mz = 0; for (const p of P) { mx += p[0]; mz += p[1]; if (occAt(td, p[0], p[1], nLand)) { bad = true; break; } } if (!bad && occAt(td, mx / P.length, mz / P.length, nLand)) bad = true; } // a landmark already stands here
if (bad) { nDrop++; (td.bldsDrop = td.bldsDrop || []).push({ P, h: B.h || 0, m: B.m || 0 }); continue; }
let A = 0, cx = 0, cz = 0; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; cx += p[0]; cz += p[1]; }
A /= 2; cx /= P.length; cz /= P.length; if (A < 0) { P.reverse(); A = -A; }
let h = B.h;
if (!h) {
const rr = r();
const nh = nbH(cx, cz);
if (nh) h = clamp(nh * (0.8 + rr * 0.4), A < 60 ? 3 : 4, A < 200 ? 14 : 200);
else h = A < 60 ? 3.5 : A < 220 ? 6.5 + rr * 2 : A < 1200 ? 8 + rr * 4 : 9 + rr * 5;
}
let base = 1e9; for (const p of P) base = Math.min(base, hfSample(HF_BUILD, p[0], p[1])); base = Math.min(base, hfSample(HF_BUILD, cx, cz)) - 0.4;
const y0 = base + (B.m || 0), y1 = base + h + 0.4; if (y1 - y0 < 1.5) continue;
if (roundLandmark(P, base, B.h || 0, B.m)) { nb++; continue; }
if (h >= 90) { const O = obb2(P); if (O) { const Lw = O.u1 - O.u0, Wd = O.v1 - O.v0; if (Wd > 0.3 && Lw / Wd > 4 && Lw > 60) { const um = (O.u0 + O.u1) / 2, vm = (O.v0 + O.v1) / 2; buildObsWheel(det, O.ux * um + O.vx * vm, base, O.uz * um + O.vz * vm, O.ux, O.uz, Math.min(Lw / 2, (h - 10) / 2)); nb++; continue; } } }
addOccluder(td, P, y0, y1);
// pick a style
const glassy = h >= 50 || (city && !med && A > 1500 && h > 36);
const indus = !glassy && A > 1600 && h < 16;
const steel = (B.m || 0) > 20 && A < 400; // floating 3D parts (wheel rims, bridges, sky decks): plain structure, no windows
const mb = steel ? det : glassy ? gMB : indus ? iMB : mMB;
const tu = glassy ? 24 : indus ? 30 : 20, tv = glassy ? 28.8 : indus ? 40 : 14.4;
let col = B.c && !DEF_COL.test(B.c) ? parseColour(B.c) : null;
if (steel) col = [228, 232, 238];
if (!col) { const pal = glassy ? PAL_G : desert ? PAL_D : indus ? PAL_I : (med || !city ? PAL_M : PAL_S); col = pal[Math.floor(r() * pal.length)]; }
// walls
let u = 0; const H = y1 - y0, vb = H / tv;
for (let i = 0; i < P.length; i++) {
const a = P[i], b = P[(i + 1) % P.length], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 0.05) continue;
const u1 = u + L / tu;
mb.quad([b[0], y0, b[1]], [a[0], y0, a[1]], [a[0], y1, a[1]], [b[0], y1, b[1]], col, [[u1, vb], [u, vb], [u, 0.002], [u1, 0.002]]);
u = u1;
}
// roof
const small = !desert && A < 260 && P.length <= 10 && H < 13 && !glassy && (!city || med);
const roofCol = desert ? [206, 200, 188] : med ? [176, 92, 62] : small ? (r() < 0.5 ? [150, 78, 58] : [92, 94, 100]) : [118 + Math.floor(r() * 20), 120 + Math.floor(r() * 20), 124 + Math.floor(r() * 20)];
// houses and low blocks get a real pitched (gable) roof along their long side, in the local roofing colour
const RC = { spa: [[70, 72, 78], [92, 60, 48], [60, 62, 66]], silverstone: [[96, 64, 52], [70, 70, 74], [120, 78, 60]], zandvoort: [[110, 62, 48], [64, 64, 68], [140, 80, 58]], redbullring: [[120, 52, 40], [80, 70, 64], [60, 60, 64]], hungaroring: [[150, 70, 50], [120, 60, 44], [90, 80, 72]], monza: [[168, 88, 60], [150, 76, 54]], barcelona: [[176, 92, 62], [160, 84, 58]], suzuka: [[62, 72, 92], [80, 82, 88], [110, 70, 54]], interlagos: [[160, 82, 60], [140, 74, 56], [120, 120, 120]], mexico: [[150, 80, 60], [120, 120, 118]], montreal: [[60, 60, 64], [90, 78, 70]], melbourne: [[150, 70, 54], [90, 92, 96], [180, 170, 150]], madrid: [[170, 90, 64], [150, 80, 58]], cota: [[90, 90, 92], [70, 64, 60]] };
const O_ = !glassy && !desert && H < 17 && A > 40 && A < 1600 && (!city || med || H < 12) && RC[td.def.id] ? obb2(P) : null; const fill = O_ ? A / ((O_.u1 - O_.u0) * (O_.v1 - O_.v0)) : 0;
if (O_ && fill > 0.8) {
const pal = RC[td.def.id], rc = pal[Math.floor(r() * pal.length)], W2 = (O_.v1 - O_.v0) / 2, rh = Math.min(4.5, Math.max(1.6, W2 * 0.7)), vm = (O_.v0 + O_.v1) / 2;
const Q = (u, v, y) => [O_.ux * u + O_.vx * v, y, O_.uz * u + O_.vz * v], e = 0.35;
const a0 = Q(O_.u0 - e, O_.v0 - e, y1), a1 = Q(O_.u1 + e, O_.v0 - e, y1), b0 = Q(O_.u0 - e, O_.v1 + e, y1), b1 = Q(O_.u1 + e, O_.v1 + e, y1), r0 = Q(O_.u0 - e, vm, y1 + rh), r1 = Q(O_.u1 + e, vm, y1 + rh);
roofMB.quad(a0, a1, r1, r0, rc); roofMB.quad(a1, a0, r0, r1, rc); roofMB.quad(b1, b0, r0, r1, rc.map(v => v * 0.9 | 0)); roofMB.quad(b0, b1, r1, r0, rc.map(v => v * 0.9 | 0));
const g0 = Q(O_.u0, O_.v0, y1), g1 = Q(O_.u0, O_.v1, y1), gr = Q(O_.u0, vm, y1 + rh), h0 = Q(O_.u1, O_.v0, y1), h1 = Q(O_.u1, O_.v1, y1), hr = Q(O_.u1, vm, y1 + rh);
det.tri(g0, g1, gr, col); det.tri(g1, g0, gr, col); det.tri(h0, h1, hr, col); det.tri(h1, h0, hr, col);
if (A > 120 && r() < 0.5) { const cu = O_.u0 + (O_.u1 - O_.u0) * (0.2 + r() * 0.6), cv = vm + (r() - 0.5) * W2; const cp2 = Q(cu, cv, y1); det.box(cp2[0], y1 + rh * 0.7, cp2[2], 0.6, rh * 1.2, 0.6, [120, 70, 56]); } // chimney
} else if (small) {
const ap = [cx, y1 + Math.min(3.2, Math.sqrt(A) * 0.28), cz];
for (let i = 0; i < P.length; i++) { const a = P[i], b = P[(i + 1) % P.length]; roofMB.tri([b[0], y1, b[1]], [a[0], y1, a[1]], ap, roofCol); }
} else {
const T = earcut2(P), s0 = roofMB.count;
for (const p of P) roofMB._v(p[0], y1, p[1], 0, 1, 0, roofCol, 0, 0);
for (let i = 0; i < T.length; i += 3) roofMB.i.push(s0 + T[i], s0 + T[i + 2], s0 + T[i + 1]);
// parapet + rooftop plant on bigger flat roofs
if (A > 300 && H > 10) {
for (let i = 0; i < P.length; i++) { const a = P[i], b = P[(i + 1) % P.length]; det.quad([b[0], y1, b[1]], [a[0], y1, a[1]], [a[0], y1 + 0.9, a[1]], [b[0], y1 + 0.9, b[1]], col.map(v => Math.round(v * 0.85))); }
const nu = Math.min(4, Math.floor(A / 400));
for (let k = 0; k < nu; k++) { const t = r(), q = P[Math.floor(r() * P.length)]; const x = lerp(cx, q[0], t * 0.6), z = lerp(cz, q[1], t * 0.6); if (pointInPoly(x, z, P)) det.box(x, y1 + 0.9, z, 2 + r() * 3, 1.8, 2 + r() * 3, [150, 152, 156]); }
}
}
nb++; kept.push({ P, y0, y1, glassy, indus, col, A }); td.blds = kept;
}
if (LANDMARK_MB.sph.count) { const sm = makeMaterial({ gloss: 0.8, metal: 0.2 }); sm.emissive = new pc.Color(0.35, 0.6, 1); sm.emissiveIntensity = 0.9; sm.update(); root.addChild(meshEntity(app, 'Landmark Dome', LANDMARK_MB.sph, sm, { castShadows: true })); }
if (LANDMARK_MB.tow.count) root.addChild(meshEntity(app, 'Landmark Tower', LANDMARK_MB.tow, makeMaterial({ gloss: 0.5 }), { castShadows: true }));
const winMat = out.winMat || (() => { const m = makeMaterial({ map: texFacade(app, false), gloss: 0.7, metal: 0.15 }); m.emissiveMap = texFacade(app, true); m.emissive = new pc.Color(0, 0, 0); m.update(); out.winMat = m; return m; })();
if (gMB.count) root.addChild(meshEntity(app, 'OSM Towers', gMB, winMat, { uv: true }));
if (mMB.count) {
let mt = out.medMat; if (!mt) { mt = makeMaterial({ map: texFacadeMed(app, false), gloss: 0.2 }); mt.emissiveMap = texFacadeMed(app, true); mt.emissive = new pc.Color(0, 0, 0); mt.update(); out.medMat = mt; }
root.addChild(meshEntity(app, 'OSM Buildings', mMB, mt, { uv: true, castShadows: true }));
}
if (iMB.count) root.addChild(meshEntity(app, 'OSM Halls', iMB, makeMaterial({ map: texSheet(app), gloss: 0.35 }), { uv: true, castShadows: true }));
if (roofMB.count) root.addChild(meshEntity(app, 'OSM Roofs', roofMB, makeMaterial({ gloss: 0.15 }), { castShadows: true }));
if (det.count) root.addChild(meshEntity(app, 'OSM Roof Details', det, makeMaterial({ gloss: 0.3 })));
// lakes, rivers, pools
const seaY = -(OD.e0 || 0) + 0.05;
const flatPoly = (mb, P, y, col) => { const T = earcut2(P), s0 = mb.count; for (const p of P) mb._v(p[0], y, p[1], 0, 1, 0, col, 0, 0); for (let i = 0; i < T.length; i += 3) mb.i.push(s0 + T[i], s0 + T[i + 2], s0 + T[i + 1]); };
const toPts = (flat) => { const P = []; for (let i = 0; i < flat.length; i += 2) P.push([flat[i] * sc, flat[i + 1] * sc]); return P; };
const wMB = new MB(); wMB.noHF = true;
(OD.wa || []).forEach((W, wi) => { (() => {
const P = toPts(W.p); if (P.length < 3) return;
let nbad = 0, y = 1e9; for (const p of P) { if (blocked(p[0], p[1], 2)) nbad++; else y = Math.min(y, hfSample(HF_BUILD, p[0], p[1])); }
if (td.lakeLevel && td.lakeLevel[wi] != null) { const lv = td.lakeLevel[wi]; let over = false; for (let i = 0; i < td.N && !over; i += 3) { const c = td.c[i]; if (td.h[i] < lv + 0.5 && pointInPoly(c[0], c[1], P)) over = true; } if (!over) { flatPoly(wMB, P, lv, [34, 74, 96]); return; } }
if (nbad > P.length * 0.3 || y > 1e8) return;
flatPoly(wMB, P, y + 0.06, [34, 74, 96]);
})(); });
for (const S of OD.sea || []) { const P = toPts(S.p); if (P.length >= 3) flatPoly(wMB, P, seaY, [24, 62, 92]); }
if (wMB.count) { const we = meshEntity(app, 'OSM Water', wMB, makeMaterial({ gloss: 0.92, metal: 0.05 })); root.addChild(we); }
out.osmSeaY = (OD.sea && OD.sea.length) ? seaY : null;
if (OD.sea && OD.sea.length) { try { out.yachts = buildYachts(app, td, root, OD, seaY, blocked); } catch (e) { console.warn('yachts', e); } }
// woods and parks: real tree cover
let nt = 0; const plantWoods = (VEG) => { if (!root.parent) { console.log('[woods] skip'); return; }
const tMB = new MB(); tMB.noHF = true; const TMAX = 4200; const cMB = new MB(); cMB.noHF = true; let nf = 0; const FMAX = 16000;
const tg2 = new SpatialGrid(150); for (let i = 0; i < td.N; i += 4) tg2.add(td.c[i][0], td.c[i][1], i);
const dTrack = (x, z) => { let b = 1e9; for (const j of tg2.near(x, z)) { const c = td.c[j], d = (c[0] - x) * (c[0] - x) + (c[1] - z) * (c[1] - z); if (d < b) b = d; } return Math.sqrt(b); };
let tbx0 = 1e9, tbx1 = -1e9, tbz0 = 1e9, tbz1 = -1e9; for (const c of td.c) { tbx0 = Math.min(tbx0, c[0] - 430); tbx1 = Math.max(tbx1, c[0] + 430); tbz0 = Math.min(tbz0, c[1] - 430); tbz1 = Math.max(tbz1, c[1] + 430); }
const leaf = [[58, 96, 44], [46, 84, 38], [72, 108, 52], [52, 90, 50]];
const TSTYLE = theme.palms ? 'palm' : (['forest', 'alps', 'mountains'].includes(theme.far) ? 'conifer' : 'broad');
for (const W of OD.w || []) {
if (nt >= TMAX && nf >= FMAX) break;
const P = toPts(W.p); if (P.length < 3) continue;
let mnx = 1e9, mxx = -1e9, mnz = 1e9, mxz = -1e9; for (const p of P) { mnx = Math.min(mnx, p[0]); mxx = Math.max(mxx, p[0]); mnz = Math.min(mnz, p[1]); mxz = Math.max(mxz, p[1]); }
mnx = Math.max(mnx, tbx0); mxx = Math.min(mxx, tbx1); mnz = Math.max(mnz, tbz0); mxz = Math.min(mxz, tbz1); if (mnx >= mxx || mnz >= mxz) continue;
let A = 0; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; } A = Math.abs(A / 2);
const want = Math.min(3200, Math.round(Math.min(A, (mxx - mnx) * (mxz - mnz)) / (W.park ? 170 : 75)));
for (let k = 0, tries = 0; k < want && tries < want * 4 && (nt < TMAX || nf < FMAX); tries++) {
const x = lerp(mnx, mxx, r()), z = lerp(mnz, mxz, r());
if (!pointInPoly(x, z, P)) continue; if (VEG && !W.park && !VEG(x, z)) continue; const dT_ = dTrack(x, z); if (dT_ > 420) continue;
const j = near(x, z); if (j >= 0) { const c = td.c[j], n = td.n[j], lat = Math.abs((x - c[0]) * n[0] + (z - c[1]) * n[1]); if (lat < td.wallOff[0][j] + 9 && lat < td.wallOff[1][j] + 9) continue; }
if (blocked(x, z, 6) || occAt(td, x, z)) continue;
if (out.osmSeaY != null && hfSample(HF_BUILD, x, z) < out.osmSeaY + 0.4) continue; // never in the harbour
if (dT_ > 150 && TSTYLE !== 'palm') { if (nf >= FMAX) continue; k++; nf++; const hh = 10 + r() * 12, cc = leaf[Math.floor(r() * leaf.length)].map(v => Math.min(255, v * 0.82 | 0)); treeCard(cMB, x, hfSample(HF_BUILD, x, z) - 0.3, z, hh, hh * (TSTYLE === 'conifer' ? 0.55 : 0.85), cc, TSTYLE === 'conifer' || r() < 0.15, r() * 3); continue; }
if (nt >= TMAX || dT_ > 220) continue;
k++; nt++;
const y = hfSample(HF_BUILD, x, z) - 0.2, h = 9 + r() * 12, rad = 2.2 + r() * 2.4, col = leaf[Math.floor(r() * leaf.length)];
tMB.box(x, y + h * 0.18, z, 0.45, h * 0.36, 0.45, [86, 64, 44]);
const conic = (y0, y1, rr, cc) => { const seg = 7; for (let s = 0; s < seg; s++) { const a0 = s / seg * Math.PI * 2, a1 = (s + 1) / seg * Math.PI * 2; tMB.tri([x, y1, z], [x + Math.cos(a1) * rr, y0, z + Math.sin(a1) * rr], [x + Math.cos(a0) * rr, y0, z + Math.sin(a0) * rr], cc); } };
const close_ = dTrack(x, z) < 130;
if (TSTYLE === 'conifer') { if (close_) { const sg = 9; const cone = (y0, y1, rr, cc) => { for (let s = 0; s < sg; s++) { const a0 = s / sg * Math.PI * 2, a1 = (s + 1) / sg * Math.PI * 2, j0 = 1 + (r() - 0.5) * 0.25; tMB.tri([x, y1, z], [x + Math.cos(a1) * rr, y0 - r() * 0.4, z + Math.sin(a1) * rr], [x + Math.cos(a0) * rr * j0, y0, z + Math.sin(a0) * rr * j0], cc); } }; cone(y + h * 0.18, y + h * 0.6, rad * 1.1, col.map(v => v * 0.85 | 0)); cone(y + h * 0.38, y + h * 0.8, rad * 0.85, col); cone(y + h * 0.58, y + h * 0.95, rad * 0.6, col.map(v => Math.min(255, v + 12))); cone(y + h * 0.78, y + h * 1.04, rad * 0.32, col.map(v => Math.min(255, v + 20))); } else { conic(y + h * 0.28, y + h * 0.82, rad, col); conic(y + h * 0.55, y + h, rad * 0.7, col.map(v => Math.min(255, v + 10))); } }
else if (TSTYLE === 'palm') { tMB.tube([x, y, z], [x + (r() - 0.5) * 1.2, y + h * 0.8, z + (r() - 0.5) * 1.2], 0.22, [120, 96, 70], 6, 0.16); const tx = x, ty = y + h * 0.8; for (let f = 0; f < 7; f++) { const a = f / 7 * Math.PI * 2 + r(); const L = 3 + r() * 1.5; tMB.tri([tx, ty + 0.3, z], [tx + Math.cos(a) * L - Math.sin(a) * 0.5, ty - 1.4, z + Math.sin(a) * L + Math.cos(a) * 0.5], [tx + Math.cos(a) * L + Math.sin(a) * 0.5, ty - 1.4, z + Math.sin(a) * L - Math.cos(a) * 0.5], [70, 120, 50]); } }
else if (close_) { const cy = y + h * 0.6; tMB.tube([x, y + h * 0.3, z], [x + rad * 0.5, y + h * 0.55, z], 0.18, [86, 64, 44], 5); tMB.tube([x, y + h * 0.32, z], [x - rad * 0.4, y + h * 0.58, z + rad * 0.3], 0.16, [86, 64, 44], 5); const nl = 4 + Math.floor(r() * 3); for (let l = 0; l < nl; l++) { const a = r() * Math.PI * 2, d = rad * (0.25 + r() * 0.55), s = rad * (0.55 + r() * 0.45), sh = (r() - 0.5) * 30 | 0; tMB.sphere(x + Math.cos(a) * d, cy + (r() - 0.3) * h * 0.25, z + Math.sin(a) * d, s, col.map(v => clamp(v + sh, 0, 255)), 6, 0.8); } }
else { const cy = y + h * 0.62; tMB.sphere(x, cy, z, rad * 1.25, col, 5, 0.85); }
}
}
try { loadRealTrees(app, td, root, TSTYLE, leaf, out.osmSeaY); } catch (e) { console.warn('mapped trees', e); }
if (cMB.count) { const cm = makeMaterial({ map: texTreeCards(app), gloss: 0.05 }); cm.opacityMap = cm.diffuseMap; cm.opacityMapChannel = 'a'; cm.alphaTest = 0.45; cm.update(); root.addChild(meshEntity(app, 'Forest Cards', cMB, cm, { uv: true })); }
if (tMB.count) root.addChild(meshEntity(app, 'OSM Trees', tMB, makeMaterial({ gloss: 0.1 }), { castShadows: true }));
td.woods = [nt, nf];
}; satVeg(app, td).then(v => { try { plantWoods(v); } catch (e) { console.warn('woods', e); } });
// the real road network around the circuit (OpenStreetMap), draped on the terrain
try { const ra = app.assets.find('roads-' + td.def.id + '.json', 'json'); const RD = ra && ra.resource && ra.resource.r;
if (RD && RD.length) { const rm = new MB(), lm2 = new MB(); rm.noHF = lm2.noHF = true;
for (const R of RD) { const w = Math.abs(R[0]) * sc, rail = R[0] < 0; const pts = []; for (let i = 1; i < R.length; i += 2) pts.push([R[i] * sc, R[i + 1] * sc]); if (pts.length < 2) continue;
const D = []; for (let i = 0; i < pts.length - 1; i++) { const a = pts[i], b = pts[i + 1], L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(1, Math.ceil(L / 5)); for (let k = 0; k < n; k++) D.push([a[0] + (b[0] - a[0]) * k / n, a[1] + (b[1] - a[1]) * k / n]); } D.push(pts[pts.length - 1]);
const col = rail ? [70, 64, 58] : w >= 9 ? [36, 37, 40] : w >= 6 ? [42, 43, 46] : w >= 4 ? [50, 50, 50] : [64, 62, 58];
for (let i = 0; i < D.length - 1; i++) { const a = D[i], b = D[i + 1]; let dx = b[0] - a[0], dz = b[1] - a[1]; const L = Math.hypot(dx, dz) || 1; dx /= L; dz /= L; const nx = dz * w / 2, nz = -dx * w / 2;
if (blocked(a[0], a[1], 1) || blocked(b[0], b[1], 1) || occAt(td, a[0], a[1])) continue;
const ya = hfSample(HF_BUILD, a[0], a[1]) + 0.12, yb = hfSample(HF_BUILD, b[0], b[1]) + 0.12;
rm.quad([a[0] - nx, ya, a[1] - nz], [b[0] - nx, yb, b[1] - nz], [b[0] + nx, yb, b[1] + nz], [a[0] + nx, ya, a[1] + nz], col);
if (!rail && w >= 8 && i % 2 === 0) { const m0 = [a[0] * 0.8 + b[0] * 0.2, a[1] * 0.8 + b[1] * 0.2], m1 = [a[0] * 0.2 + b[0] * 0.8, a[1] * 0.2 + b[1] * 0.8], ex = dz * 0.09, ez = -dx * 0.09; lm2.quad([m0[0] - ex, ya + 0.03, m0[1] - ez], [m1[0] - ex, yb + 0.03, m1[1] - ez], [m1[0] + ex, yb + 0.03, m1[1] + ez], [m0[0] + ex, ya + 0.03, m0[1] + ez], [235, 235, 230]); }
if (!rail && w >= 6) for (const sd of [-1, 1]) { const ox = nx * 0.92 * sd, oz = nz * 0.92 * sd, ex = dz * 0.07, ez = -dx * 0.07; lm2.quad([a[0] + ox - ex, ya + 0.025, a[1] + oz - ez], [b[0] + ox - ex, yb + 0.025, b[1] + oz - ez], [b[0] + ox + ex, yb + 0.025, b[1] + oz + ez], [a[0] + ox + ex, ya + 0.025, a[1] + oz + ez], [220, 220, 215]); }
if (rail) for (const sd of [-0.72, 0.72]) { const ox = dz * sd, oz = -dx * sd, ex = dz * 0.06, ez = -dx * 0.06; lm2.quad([a[0] + ox - ex, ya + 0.08, a[1] + oz - ez], [b[0] + ox - ex, yb + 0.08, b[1] + oz - ez], [b[0] + ox + ex, yb + 0.08, b[1] + oz + ez], [a[0] + ox + ex, ya + 0.08, a[1] + oz + ez], [70, 70, 74]); }
} }
if (rm.count) root.addChild(meshEntity(app, 'Real Roads', rm, makeMaterial({ gloss: 0.22 })));
if (lm2.count) root.addChild(meshEntity(app, 'Road Lines', lm2, makeMaterial({ gloss: 0.3 })));
} } catch (e) { console.warn('roads', e); }
// the real skyline: tall buildings up to ~2 km away
try { const fa = app.assets.find('far-' + td.def.id + '.json', 'json'); const FAR = fa && fa.resource && fa.resource.far; if (FAR && FAR.length) { const fm = new MB(); fm.noHF = true; const Bd = td.bounds; for (const F of FAR) { const P = []; for (let i = 0; i < F.p.length; i += 2) P.push([F.p[i] * sc, F.p[i + 1] * sc]); if (P.length < 3) continue; let A2 = 0, cx = 0, cz = 0; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A2 += p[0] * q[1] - q[0] * p[1]; cx += p[0]; cz += p[1]; } cx /= P.length; cz /= P.length; if (A2 < 0) P.reverse(); if (occAt(td, cx, cz)) continue; const inB = cx > Bd.minx + 5 && cx < Bd.maxx - 5 && cz > Bd.minz + 5 && cz < Bd.maxz - 5; const base = inB ? hfSample(HF_BUILD, cx, cz) - 1 : (out.osmSeaY != null ? Math.min(td.edgeLevel || 0, out.osmSeaY + 2) : (td.edgeLevel || 0)) - 1.2; const y0 = base + (F.m && Math.abs(A2) / 2 > 2500 ? F.m : 0), y1 = base + F.h; const col = PAL_G[Math.floor(r() * PAL_G.length)]; let u = 0; const vb = (y1 - y0) / 28.8; for (let i = 0; i < P.length; i++) { const a = P[i], b = P[(i + 1) % P.length], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 0.1) continue; const u1 = u + L / 24; fm.quad([b[0], y0, b[1]], [a[0], y0, a[1]], [a[0], y1, a[1]], [b[0], y1, b[1]], col, [[u1, vb], [u, vb], [u, 0.002], [u1, 0.002]]); u = u1; } const T = earcut2(P), s0 = fm.count; for (const p of P) fm._v(p[0], y1, p[1], 0, 1, 0, [120, 124, 130], 0.5, 0.5); for (let i = 0; i < T.length; i += 3) fm.i.push(s0 + T[i], s0 + T[i + 2], s0 + T[i + 1]); addOccluder(td, P, y0, y1); } if (fm.count) root.addChild(meshEntity(app, 'Real Skyline', fm, out.winMat || winMat, { uv: true })); } } catch (e) { console.warn('skyline', e); }
try { dressWorld(app, td, theme, root, kept, out); } catch (e) { console.warn('dress', e); }
try { g3dStart(app, td, root, theme); } catch (e) { console.warn('g3d', e); } // the real scanned 3D city streams in after the track is ready
out.osm = { buildings: nb, dropped: nDrop, trees: nt };
return true;
}
// corrugated cladding for big halls / warehouses
function texSheet(app) {
return canvasTex(app, 256, 256, (g, w, h) => {
g.fillStyle = '#e8e8e6'; g.fillRect(0, 0, w, h);
for (let x = 0; x < w; x += 8) { g.fillStyle = 'rgba(0,0,0,0.07)'; g.fillRect(x, 0, 3, h); }
g.fillStyle = 'rgba(40,60,80,0.55)'; for (let x = 10; x < w; x += 64) g.fillRect(x, h * 0.62, 40, h * 0.1);
g.fillStyle = 'rgba(0,0,0,0.12)'; g.fillRect(0, h * 0.94, w, h * 0.06);
}, true);
}

// is this spot clear of every OTHER part of the circuit (its road, run-off and barriers)?
function trackClear(td, x, z, i, r) {
if (!td._cg) { td._cg = new SpatialGrid(40); for (let k = 0; k < td.N; k += 2) td._cg.add(td.c[k][0], td.c[k][1], k); }
for (const k of td._cg.near(x, z)) {
const di = Math.abs(k - i); if (Math.min(di, td.N - di) < Math.round(70 / td.ds)) continue;
const c = td.c[k], lim = r + Math.max(td.wallOff[0][k], td.wallOff[1][k]);
if ((c[0] - x) * (c[0] - x) + (c[1] - z) * (c[1] - z) < lim * lim) return false;
}
return true;
}

// real satellite colours for the ground away from the track (Sentinel-2 cloudless by EOX, loaded when the track opens)
let SAT_TEX = null;
function texGroundDetail(app) {
if (texGroundDetail.t) return texGroundDetail.t;
const S = 256, cv = document.createElement('canvas'); cv.width = cv.height = S; const x = cv.getContext('2d'), im = x.createImageData(S, S), r = mulberry32(77);
const v = new Float32Array(S * S); for (let i = 0; i < S * S; i++) v[i] = r();
for (let o = 1; o <= 3; o++) { const k = 1 << o; for (let y = 0; y < S; y += k) for (let xx = 0; xx < S; xx += k) { const a = (r() - 0.5) * 0.5; for (let dy = 0; dy < k; dy++) for (let dx = 0; dx < k; dx++) v[(y + dy) * S + xx + dx] += a / o; } }
for (let i = 0; i < S * S; i++) { const c = Math.max(0, Math.min(255, 128 + (v[i] - 0.5) * 34)); im.data[i * 4] = im.data[i * 4 + 1] = im.data[i * 4 + 2] = c; im.data[i * 4 + 3] = 255; }
x.putImageData(im, 0, 0);
const t = new pc.Texture(app.graphicsDevice, { width: S, height: S, mipmaps: true, addressU: pc.ADDRESS_REPEAT, addressV: pc.ADDRESS_REPEAT, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR }); t.anisotropy = 8; t.setSource(cv); return (texGroundDetail.t = t);
}
function meanColour(src, veg) {
const S = 64, cv = document.createElement('canvas'); cv.width = cv.height = S; const x = cv.getContext('2d'); x.drawImage(src, 0, 0, S, S); const d = x.getImageData(0, 0, S, S).data;
let r = 0, g = 0, b = 0, n = 0, R = 0, G = 0, B = 0, N = 0; for (let i = 0; i < d.length; i += 4) { R += d[i]; G += d[i + 1]; B += d[i + 2]; N++; if (veg && d[i + 1] > d[i] + 4 && d[i + 1] > d[i + 2]) { r += d[i]; g += d[i + 1]; b += d[i + 2]; n++; } }
return n > N * 0.15 ? [r / n, g / n, b / n] : [R / N, G / N, B / N];
}
function loadSatellite(app, td, mat, grassMat, grassTex) {
const id = td && td.def && td.def.id; if (!id || td.def.custom) return;
const a = app.assets.find('sat-' + id + '.json', 'json'); if (!a) return;
const apply = () => {
const R = a.resource; if (!R || !R.img) return;
const img = new Image();
img.onload = () => {
const cur = pc.Application.getApplication(); if (!cur || !window.f1 || window.f1.td !== td) return; // the player already moved on to another track
if (SAT_TEX) { try { SAT_TEX.destroy(); } catch (e) { } }
const t = new pc.Texture(app.graphicsDevice, { width: img.width, height: img.height, format: pc.PIXELFORMAT_SRGBA8 != null ? pc.PIXELFORMAT_SRGBA8 : pc.PIXELFORMAT_RGBA8, mipmaps: true, addressU: pc.ADDRESS_CLAMP_TO_EDGE, addressV: pc.ADDRESS_CLAMP_TO_EDGE, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR });
t.anisotropy = 8; t.setSource(img); SAT_TEX = t;
mat.diffuseMap = t; mat.diffuseMapTiling = new pc.Vec2(1, 1);

mat.update();
// tint the close-up grass so it matches the real ground colour around this circuit (no hard seam)
try { if (grassMat && grassTex && grassTex.getSource()) { const A = meanColour(img, true), B = meanColour(grassTex.getSource(), false); const k = i => Math.max(0.68, Math.min(1.3, 0.5 + 0.5 * A[i] / Math.max(8, B[i]))); grassMat.diffuse = new pc.Color(k(0), k(1), k(2)); grassMat.update(); } } catch (e) { console.warn('tint', e); }
};
img.src = R.img;
};
if (a.loaded && a.resource) apply(); else { a.once('load', apply); a.once('error', () => setTimeout(() => { try { a.unload(); a.once('load', apply); app.assets.load(a); } catch (e) { } }, 1500)); app.assets.load(a); } // one retry on a network hiccup
}

// =====================================================================
//  RACE WEEKEND: full 20-car grid (two drivers per team), qualifying, flags, tyre rule
// =====================================================================
const MATE_NAMES = [['J. Mercer', 9, 'AUS', '&#127462;&#127482;'], ['M. Rossi', 5, 'ITA', '&#127470;&#127481;'], ['C. Dubois', 11, 'FRA', '&#127467;&#127479;'], ['H. Tanaka', 18, 'JPN', '&#127471;&#127477;'], ['B. Silva', 23, 'BRA', '&#127463;&#127479;'], ['O. Bergstrom', 27, 'SWE', '&#127480;&#127466;'], ['N. Adeyemi', 30, 'NGR', '&#127475;&#127468;'], ['F. Weber', 38, 'AUT', '&#127462;&#127481;'], ['A. Laurent', 41, 'MON', '&#127474;&#127464;'], ['V. Petrov', 55, 'BUL', '&#127463;&#127468;'], ['G. Walsh', 3, 'IRL', '&#127470;&#127466;']];
for (const m of MATE_NAMES) if (!AI_NAT[m[0]]) AI_NAT[m[0]] = [m[2], m[3]];
// every AI car in a race: both drivers of each team, minus the player's seat
function raceEntries(playerTeam) {
const out = [];
TEAMS.forEach((t, k) => {
const lead = k === 0 ? Object.assign({}, t, { driver: MATE_NAMES[0][0], num: MATE_NAMES[0][1], uid: t.short + '1' }) : Object.assign({}, t, { uid: t.short + '1' });
const m = MATE_NAMES[(k + 1) % MATE_NAMES.length];
const mate = Object.assign({}, t, { driver: m[0], num: m[1], uid: t.short + '2' });
if (playerTeam && t.short === playerTeam.short) out.push(k === 0 ? lead : mate); else out.push(lead, mate);
});
return out.slice(0, 19);
}
function idealLapTime(td) { let T = 0; for (let i = 0; i < td.N; i++) T += td.ds / Math.max(6, td.vIdeal[i]); return T; }
// qualifying is over: rank everybody, show the classification, then line up for the race
function endQuali(game) {
if (game._qEnd) return; game._qEnd = true;
const s = game.settings, td = game.td, lv = AI_LEVELS[s.ai] || AI_LEVELS.Pro;
const valid = game.lapTimes.filter(l => l.valid).map(l => l.t); const best = valid.length ? Math.min(...valid) : null;
const ents = raceEntries(game.playerTeam || TEAMS[0]); const r = mulberry32((Date.now() & 0xffff) + 7);
// team strength: earlier teams in the list are stronger, teammates are close, a bit of weekend luck
const scored = ents.map((e, k) => ({ e, sc: k + (r() - 0.5) * 6 })).sort((a, b) => a.sc - b.sc);
const Tref = idealLapTime(td);
const rows = scored.map((o, k) => { const pace = lv[1] - (lv[1] - lv[0]) * (k / 18) + (r() - 0.5) * 0.008; o.e.pace = pace; return { e: o.e, t: Tref / pace * 1.035 * (1 + (r() - 0.5) * 0.004) }; });
rows.push({ me: true, t: best });
rows.sort((a, b) => (a.t == null) - (b.t == null) || a.t - b.t);
const pos = rows.findIndex(x => x.me) + 1;
game._quali = { order: rows.filter(x => !x.me).map(x => x.e), pos, rows };
game.paused = true;
const pole = rows[0].t;
let h = '<div class="card pan" style="max-height:90vh;overflow:auto;min-width:min(30em,92vw)"><div class="sub" style="letter-spacing:.2em;color:#e10600;font-weight:800">' + gpOf(game)[2] + ' ' + gpOf(game)[0].toUpperCase() + '</div><h1>QUALIFYING <span>RESULT</span></h1><table style="width:100%;border-collapse:collapse;font-size:.92em">';
rows.forEach((x, k) => {
const tm = x.me ? (game.playerTeam || TEAMS[0]) : x.e, nm = x.me ? playerFull() : x.e.driver;
const gap = x.t == null ? 'NO TIME' : k === 0 ? fmtTime(x.t) : '+' + (x.t - pole).toFixed(3);
h += '<tr style="' + (x.me ? 'background:rgba(217,119,87,.35)' : '') + (k === 9 ? ';border-bottom:2px solid #e10600' : '') + '"><td style="padding:.18em .4em;font-weight:800">' + (k + 1) + '</td><td><span style="display:inline-block;width:.3em;height:1em;background:' + tm.c1 + ';margin-right:.5em;vertical-align:middle"></span>' + nm + '</td><td style="opacity:.7">' + tm.name + '</td><td style="text-align:right;font-variant-numeric:tabular-nums">' + gap + '</td></tr>';
});
h += '</table><p class="sub" style="margin:.6em 0">You start <b>P' + pos + '</b> of 20.' + (best == null ? ' No valid lap, so you start from the back.' : '') + '</p><div class="opts"><button id="f1qgo" class="go">START THE RACE &#9654;</button></div></div>';
let el = document.getElementById('f1qres'); if (!el) { el = document.createElement('div'); el.id = 'f1qres'; el.style.cssText = 'position:absolute;inset:0;display:flex;align-items:center;justify-content:center;background:rgba(0,0,0,.55);pointer-events:auto;z-index:30'; game.hud.root.appendChild(el); }
el.innerHTML = h; el.style.display = 'flex';
el.querySelector('#f1qgo').onclick = () => {
el.style.display = 'none'; s.mode = 'race'; s.grid = pos; game._qualiNext = true; game._qEnd = false;
try { game.startSession(); } finally { game._qualiNext = false; }
};
}
// flags on the HUD: yellow for a stopped car ahead, blue when a leader is about to lap you; plus the two-compound rule
function updateFlags(game, dt) {
if (!game.hud || !game.hud.root || !game.td) return;
let el = game._flagEl; if (!el) { el = game._flagEl = document.createElement('div'); el.id = 'f1flag'; el.style.cssText = 'position:absolute;left:50%;top:4.2em;transform:translateX(-50%);padding:.35em 1.1em;border-radius:.3em;font-weight:900;letter-spacing:.14em;font-size:.95em;display:none;pointer-events:none;box-shadow:0 6px 20px rgba(0,0,0,.45)'; game.hud.root.appendChild(el); }
if (game.time < 0.05 || !game._usedComp) { game._usedComp = new Set(); game._tyreWarned = false; }
if (game.compound) game._usedComp.add(game.compound);
const s = game.settings, td = game.td, race = s.mode === 'race';
let flag = null;
if ((race || s.mode === 'quali') && game.state !== 'finished' && game.ai) {
for (const a of game.ai) {
if (!(a.retired || (a.spinT || 0) > 0)) continue;
const d = td.fwd(game.pIdx, Math.round(a.s) % td.N) * td.ds;
if (d > 0 && d < 380) { flag = a.retired ? 'dy' : 'y'; break; }
}
if (!flag && race && game.standings && game.state === 'go' && (game.time || 0) > 75) {
const st = game.standings(), me = st.find(x => x.car.isPlayer);
if (me) for (const x of st) { if (x.car.isPlayer || x.retired) continue; const lead = (x.prog - me.prog) * td.ds; if (lead > td.N * td.ds - 140 && lead < td.N * td.ds + 5) { flag = 'b'; break; } }
}
}
if (game.vsc) flag = null;
if (flag !== game._flag) {
game._flag = flag;
if (!flag) el.style.display = 'none';
else {
el.style.display = '';
if (flag === 'b') { el.style.background = '#1565ff'; el.style.color = '#fff'; el.textContent = 'BLUE FLAG · LET THE LEADER THROUGH'; }
else { el.style.background = '#ffd400'; el.style.color = '#111'; el.textContent = (flag === 'dy' ? 'DOUBLE YELLOW' : 'YELLOW FLAG') + ' · SLOW DOWN, NO OVERTAKING'; }
}
}
// two dry compounds in a dry race (5 laps or more)
if (race && !game.finished && s.laps >= 5 && !game.wetness && !game._tyreWarned && game.lapsDone === s.laps - 2 && game._usedComp.size < 2) {
game._tyreWarned = true; Voice.say('Box, box. We still have to use a second tyre compound this race.', true);
}
}
function tyreRulePenalty(game) {
const s = game.settings; if (s.mode !== 'race' || s.laps < 5 || game.wetness || !game._usedComp) return;
for (const c of game._usedComp) if (COMPOUNDS[c] && COMPOUNDS[c].wet) return;
if (game._usedComp.size < 2) { game.penalty += 10; game.hud.flash('+10s: TWO DRY COMPOUNDS NOT USED', 3); }
}

// =====================================================================
//  SAFETY CAR: a real car comes out, picks up the leader, the field bunches up behind it, no overtaking
// =====================================================================
function buildSafetyCar(app) {
const e = new pc.Entity('Safety Car');
const mb = new MB(), body = [196, 200, 206], dark = [28, 30, 36], glass = [40, 52, 66];
// low GT body (front of the car faces -Z, like lookAt)
mb.box(0, 0.42, 0, 1.96, 0.46, 4.62, body);
mb.box(0, 0.7, 0.35, 1.9, 0.22, 2.6, body);
mb.box(0, 0.62, -1.75, 1.86, 0.16, 1.1, body);
mb.box(0, 0.98, 0.25, 1.52, 0.42, 1.9, glass);
mb.box(0, 1.2, 0.25, 1.4, 0.06, 1.6, body);
mb.box(0, 0.32, -2.32, 1.7, 0.22, 0.06, dark);
mb.box(0, 0.36, 2.32, 1.8, 0.24, 0.06, [150, 20, 20]);
for (const sx of [-1, 1]) for (const sz of [-1.45, 1.45]) mb.box(sx * 0.9, 0.34, sz, 0.3, 0.68, 0.68, dark);
mb.box(0, 0.52, -0.2, 1.98, 0.08, 2.2, [20, 150, 120]); // green stripe
e.addChild(meshEntity(app, 'sc body', mb, makeMaterial({ gloss: 0.85, metal: 0.35 })));
const lb = new MB(); lb.box(-0.45, 1.3, 0.3, 0.6, 0.12, 0.24, [255, 140, 0]); lb.box(0.45, 1.3, 0.3, 0.6, 0.12, 0.24, [255, 140, 0]); lb.box(0, 1.27, 0.3, 0.3, 0.08, 0.24, [40, 160, 40]);
const lm = makeMaterial({ gloss: 0.6 }); lm.emissive = new pc.Color(1, 0.55, 0); lm.emissiveIntensity = 2; lm.update();
e.addChild(meshEntity(app, 'sc lights', lb, lm));
e._lightMat = lm;
e.addComponent('collision', { type: 'box', halfExtents: new pc.Vec3(0.98, 0.6, 2.3), linearOffset: new pc.Vec3(0, 0.6, 0) }); e.addComponent('rigidbody', { type: 'kinematic' });
return e;
}
function deploySC(game, who) {
const s = game.settings, td = game.td;
if (s.mode !== 'race' || game.state !== 'go' || game.finished || (game.sc && game.sc.on) || game.lapsDone >= s.laps - 1 || game.lapsDone < 0) return false;
const st = game.standings(); if (!st.length) return false;
const leader = st[0].car, lp = leader.isPlayer ? game.playerProgress : leader.progress;
if (lp == null || isNaN(lp)) return false;
if (!game.scModel) { game.scModel = buildSafetyCar(game.app); game.app.root.addChild(game.scModel); }
game.scModel.enabled = true;
game.sc = { on: true, prog: lp + 260 / td.ds, prog0: lp + 260 / td.ds, v: 30, t: 0, ending: false, pen: false };
game.vsc = null;
game.hud.flash('SAFETY CAR DEPLOYED' + (who ? ' - ' + who + ' crashed' : ''), 3.5);
Voice.say('Safety car, safety car. Stay behind the car in front, no overtaking.', true);
try { lowerThird(game.hud, 'SAFETY CAR', 'Field bunches up · no overtaking', '#ffd400', 4); } catch (e) { }
return true;
}
function updateSC(game, dt) {
const sc = game.sc, td = game.td;
let el = game._scEl;
if (!el && game.hud && game.hud.root) { el = game._scEl = document.createElement('div'); el.style.cssText = 'position:absolute;left:50%;top:7em;transform:translateX(-50%);padding:.4em 1.2em;border-radius:.3em;font-weight:900;letter-spacing:.16em;background:#ffd400;color:#111;display:none;pointer-events:none;box-shadow:0 6px 20px rgba(0,0,0,.45)'; game.hud.root.appendChild(el); }
if (!sc || !sc.on) { if (el) el.style.display = 'none'; if (game.scModel && game.scModel.enabled && !(sc && sc.on)) game.scModel.enabled = false; return; }
if (game.finished || game.settings.mode !== 'race') { sc.on = false; return; }
sc.t += dt;
const N = td.N;
// gap from the leader to the safety car
const st = game.standings(); const leader = st[0] && st[0].car; const lp = leader ? (leader.isPlayer ? game.playerProgress : leader.progress) : sc.prog;
const gapLead = (sc.prog - lp) * td.ds;
const i = Math.floor(sc.prog) % N, prof = td.vIdeal[(i + 3) % N];
let target = Math.min(prof * 0.6, 52);
if (gapLead > 140) target = Math.min(target, 22); // wait for the leader
if (sc.ending) target = Math.min(prof * 0.75, 62);
sc.v += clamp(target - sc.v, -14 * dt, 7 * dt);
sc.prog += sc.v * dt / td.ds;
// place the car on the racing line
const s0 = sc.prog % N, i0 = Math.floor(s0), f = s0 - i0, a = td.rlp[i0 % N], b = td.rlp[(i0 + 1) % N], c = td.rlp[(i0 + 6) % N];
const x = a[0] + (b[0] - a[0]) * f, z = a[1] + (b[1] - a[1]) * f, y = (td.h ? td.h[i0 % N] : 0);
const m = game.scModel; m.setPosition(x, y, z); m.lookAt(c[0], (td.h ? td.h[(i0 + 6) % N] : 0), c[1]);
const blink = Math.sin(sc.t * 12) > 0; if (m._lightMat) { m._lightMat.emissive = blink && !sc.ending ? new pc.Color(1, 0.55, 0) : new pc.Color(0.08, 0.04, 0); m._lightMat.update(); }
// the player may not pass the safety car
if (!sc.pen && game.playerProgress > sc.prog - 2 / td.ds && game.playerProgress < sc.prog + 30 / td.ds) {
sc.pen = true; game.penalty += 10; game.hud.flash('+10s PENALTY: OVERTOOK THE SAFETY CAR', 3);
}
// after a full lap leading the train it comes in
if (!sc.ending && (sc.prog - sc.prog0) * td.ds > N * td.ds * 0.9 && gapLead < 80) {
sc.ending = true; game.hud.flash('SAFETY CAR IN THIS LAP', 3); Voice.say('Safety car in this lap. Get ready for the restart.', true);
}
if (sc.ending && td.pitFrom != null && td.fwd(i, td.pitFrom) < 4) {
sc.on = false; m.enabled = false; game.hud.flash('GREEN FLAG - RACING RESUMES', 3);
try { lowerThird(game.hud, 'GREEN FLAG', 'Safety car in · racing resumes', '#00a651', 3.5); } catch (e) { }
}
if (el) { el.style.display = ''; el.textContent = sc.ending ? 'SAFETY CAR IN THIS LAP' : 'SAFETY CAR · NO OVERTAKING'; }
}

// =====================================================================
//  DETAIL PASS: shop fronts, awnings, balconies, cornices, rooftop clutter, street lamps,
//  street trees, bushes and rocks, paddock motorhomes. Only near the track, to stay fast.
// =====================================================================
function texShops(app) {
return canvasTex(app, 512, 128, (g, w, h) => {
g.fillStyle = '#d8d2c8'; g.fillRect(0, 0, w, h);
const signs = ['#b8312f', '#1f5f8b', '#2e7d32', '#6a1b9a', '#d48806', '#263238', '#00838f', '#ad1457'];
for (let k = 0; k < 4; k++) {
const x0 = k * 128 + 6, sc = signs[(k * 3 + 1) % signs.length];
g.fillStyle = sc; g.fillRect(x0, 8, 116, 22);
g.fillStyle = 'rgba(255,255,255,0.85)'; g.font = 'bold 14px Arial'; g.fillText(['CAFE', 'BOUTIQUE', 'BAR', 'PHARMACIE', 'BANK', 'GELATO', 'HOTEL', 'TABAC'][(k * 5 + 2) % 8], x0 + 8, 24);
g.fillStyle = '#2b3440'; g.fillRect(x0 + 4, 36, 70, 84); g.fillStyle = 'rgba(160,200,230,0.35)'; g.fillRect(x0 + 6, 38, 66, 40);
g.fillStyle = '#4a3a2a'; g.fillRect(x0 + 82, 44, 30, 76); g.fillStyle = 'rgba(180,210,230,0.4)'; g.fillRect(x0 + 86, 50, 22, 30);
g.fillStyle = '#9e9689'; g.fillRect(x0 - 6, 0, 6, h);
}
g.fillStyle = 'rgba(0,0,0,0.25)'; g.fillRect(0, h - 6, w, 6);
}, true);
}
function dressWorld(app, td, theme, root, kept, out) {
const r = mulberry32(td.N * 31 + 9), med = theme.style === 'med', city = !!td.def.street || (theme.city || 0) >= 0.5;
const dg = new SpatialGrid(60); for (let i = 0; i < td.N; i += 3) dg.add(td.c[i][0], td.c[i][1], i);
const dTrack = (x, z) => { let b = 1e9; for (const j of dg.near(x, z)) { const c = td.c[j], d = (c[0] - x) * (c[0] - x) + (c[1] - z) * (c[1] - z); if (d < b) b = d; } return Math.sqrt(b); };
const shop = new MB(), det = new MB(), glassD = new MB(); shop.noHF = det.noHF = glassD.noHF = true;
let nBal = 0; const BAL_MAX = 3500, AWN = [[176, 40, 40], [30, 90, 140], [40, 120, 60], [200, 140, 30], [120, 40, 110], [60, 60, 60]];
for (const K of kept) {
const P = K.P, n = P.length; let cx = 0, cz = 0; for (const p of P) { cx += p[0]; cz += p[1]; } cx /= n; cz /= n;
const dT = dTrack(cx, cz); if (dT > 190) continue;
const H = K.y1 - K.y0, floors = Math.floor(H / 3.2), col = K.col, dark = col.map(v => Math.round(v * 0.78));
for (let i = 0; i < n; i++) {
const a = P[i], b = P[(i + 1) % n], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 3) continue;
const tx = (b[0] - a[0]) / L, tz = (b[1] - a[1]) / L, nx = tz, nz = -tx; // outward (polygons are CCW)
const o = (s, off) => [a[0] + tx * s + nx * off, a[1] + tz * s + nz * off];
// ground-floor shops on city streets
if ((city || med) && !K.indus && H > 7 && L > 5) {
const p0 = o(0, 0.06), p1 = o(L, 0.06), y0 = K.y0, y1 = K.y0 + 4.2, u1 = L / 16;
shop.quad([p1[0], y0, p1[1]], [p0[0], y0, p0[1]], [p0[0], y1, p0[1]], [p1[0], y1, p1[1]], [255, 255, 255], [[u1, 1], [0, 1], [0, 0], [u1, 0]]);
if (med && r() < 0.6) { const ac = AWN[Math.floor(r() * AWN.length)]; const q0 = o(L * 0.08, 0.6), q1 = o(L * 0.92, 0.6); det.box((q0[0] + q1[0]) / 2, y1 - 0.5, (q0[1] + q1[1]) / 2, L * 0.84, 0.12, 1.3, ac, Math.atan2(tx, tz) + Math.PI / 2); }
}
// cornice line at the top and a band between floors
if (!K.glassy && H > 6) { const q = o(L / 2, 0.18); det.box(q[0], K.y1 - 0.25, q[1], L, 0.5, 0.36, dark, Math.atan2(tx, tz) + Math.PI / 2); if (floors > 2) det.box(q[0], K.y0 + 4.4, q[1], L, 0.25, 0.28, dark, Math.atan2(tx, tz) + Math.PI / 2); }
// glass towers: vertical mullions
if (K.glassy && L > 6) { const step = 3; for (let s = step; s < L - 1; s += step) { const q = o(s, 0.08); glassD.box(q[0], (K.y0 + K.y1) / 2, q[1], 0.18, H, 0.16, [70, 78, 88], Math.atan2(tx, tz) + Math.PI / 2); } }
// balconies on apartments
if (!K.glassy && !K.indus && floors >= 3 && L > 6 && nBal < BAL_MAX && (med || r() < 0.55)) {
const bw = Math.min(L * 0.7, 3 + r() * 4), along = L / 2, q = o(along, 0.55), yaw = Math.atan2(tx, tz) + Math.PI / 2;
for (let f = 1; f < floors; f++) {
if (nBal >= BAL_MAX) break; const y = K.y0 + f * 3.2 + 0.1;
det.box(q[0], y, q[1], bw, 0.14, 1.1, [200, 198, 192], yaw);
const qr = o(along, 1.08); det.box(qr[0], y + 0.55, qr[1], bw, 1.0, 0.05, [60, 62, 66], yaw);
nBal++;
}
}
}
// rooftop clutter
if (H > 9 && K.A > 150) {
const k = 1 + Math.floor(r() * 3);
for (let j = 0; j < k; j++) {
const q = P[Math.floor(r() * n)], x = lerp(cx, q[0], 0.4 * r()), z = lerp(cz, q[1], 0.4 * r()); if (!pointInPoly(x, z, P)) continue;
const kind = r();
if (kind < 0.35) det.tube([x, K.y1, z], [x, K.y1 + 2.2, z], 0.9, [150, 150, 150], 10);
else if (kind < 0.6) det.tube([x, K.y1, z], [x, K.y1 + 4 + r() * 6, z], 0.05, [90, 90, 90], 5);
else det.box(x, K.y1 + 0.6, z, 2 + r() * 2, 1.2, 1.5 + r(), [170, 172, 176]);
}
}
}
if (shop.count) root.addChild(meshEntity(app, 'Shop Fronts', shop, makeMaterial({ map: texShops(app), gloss: 0.4 }), { uv: true }));
if (det.count) root.addChild(meshEntity(app, 'Facade Details', det, makeMaterial({ gloss: 0.3 }), { castShadows: true }));
if (glassD.count) root.addChild(meshEntity(app, 'Mullions', glassD, makeMaterial({ gloss: 0.6, metal: 0.4 })));
// street lamps + street trees along the outside of the barriers
const props = new MB(); props.noHF = true; const lamps = [];
const stepL = Math.max(10, Math.round((city ? 32 : 60) / td.ds));
for (let i = 0; i < td.N; i += stepL) for (const s of [0, 1]) {
const sg = s === 0 ? 1 : -1; if (td.pitLat && !isNaN(td.pitLat[i]) && Math.sign(td.pitLat[i]) === sg) continue;
const off = sg * (td.wallOff[s][i] + (city ? 3.2 : 5.5)), p = td.pointAt(i, off);
if (!trackClear(td, p[0], p[1], i, 2) || occAt(td, p[0], p[1])) continue;
const y = hfSample(HF_BUILD, p[0], p[1]);
if (city) {
const n = td.n[i], ax = -sg * n[0], az = -sg * n[1];
props.tube([p[0], y, p[1]], [p[0], y + 9, p[1]], 0.12, [70, 74, 80], 6);
props.tube([p[0], y + 9, p[1]], [p[0] + ax * 1.6, y + 9.4, p[1] + az * 1.6], 0.07, [70, 74, 80], 5);
props.box(p[0] + ax * 1.8, y + 9.25, p[1] + az * 1.8, 0.7, 0.18, 0.35, [230, 230, 220]);
}
if (city && r() < 0.7) { const q = td.pointAt(i + Math.round(stepL / 2), off + sg * 1.5); if (trackClear(td, q[0], q[1], i, 2) && !occAt(td, q[0], q[1])) { const yy = hfSample(HF_BUILD, q[0], q[1]); if (theme.palms) { props.tube([q[0], yy, q[1]], [q[0], yy + 8, q[1]], 0.2, [120, 96, 70], 6, 0.14); for (let f = 0; f < 6; f++) { const a = f / 6 * Math.PI * 2; props.tri([q[0], yy + 8.3, q[1]], [q[0] + Math.cos(a) * 3.2 - Math.sin(a) * 0.4, yy + 6.9, q[1] + Math.sin(a) * 3.2 + Math.cos(a) * 0.4], [q[0] + Math.cos(a) * 3.2 + Math.sin(a) * 0.4, yy + 6.9, q[1] + Math.sin(a) * 3.2 - Math.cos(a) * 0.4], [70, 120, 50]); } } else { props.tube([q[0], yy, q[1]], [q[0], yy + 3.5, q[1]], 0.18, [96, 74, 54], 6); props.sphere(q[0], yy + 5.2, q[1], 2.4, [64, 104, 52], 6, 0.9); } } }
}
if (props.count) root.addChild(meshEntity(app, 'Street Props', props, makeMaterial({ gloss: 0.35 }), { castShadows: true }));
// bushes, shrubs and rocks on the open ground near the track
const bush = new MB(); bush.noHF = true; let nb = 0; const NB = (city || theme.ground === 'urban') ? 0 : 1800;
let bx0 = 1e9, bx1 = -1e9, bz0 = 1e9, bz1 = -1e9; for (const c of td.c) { bx0 = Math.min(bx0, c[0]); bx1 = Math.max(bx1, c[0]); bz0 = Math.min(bz0, c[1]); bz1 = Math.max(bz1, c[1]); }
for (let t = 0; t < NB * 6 && nb < NB; t++) {
const x = lerp(bx0 - 160, bx1 + 160, r()), z = lerp(bz0 - 160, bz1 + 160, r()); const d = dTrack(x, z);
if (d > 170 || d < 14) continue;
const j = (() => { let bi = -1, bd = 1e9; for (const q of dg.near(x, z)) { const c = td.c[q], dd = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (dd < bd) { bd = dd; bi = q; } } return bi; })();
if (j >= 0) { const c = td.c[j], n = td.n[j], lat = Math.abs((x - c[0]) * n[0] + (z - c[1]) * n[1]); if (lat < Math.max(td.wallOff[0][j], td.wallOff[1][j]) + 4) continue; }
if (occAt(td, x, z) || (out.inSea && out.inSea(x, z, 10))) continue;
const y = hfSample(HF_BUILD, x, z); nb++;
if (r() < 0.22) { const s = 0.4 + r() * 0.9; bush.sphere(x, y + s * 0.3, z, s, [128 + r() * 20 | 0, 124, 116], 5, 0.55); }
else { const s = 0.7 + r() * 1.3, gc = theme.palms || theme.ground === 'sand' ? [120, 120, 70] : [52 + r() * 30 | 0, 92 + r() * 30 | 0, 40]; bush.sphere(x, y + s * 0.45, z, s, gc, 6, 0.7); if (r() < 0.5) bush.sphere(x + s * 0.7, y + s * 0.35, z + s * 0.3, s * 0.7, gc.map(v => Math.min(255, v + 12)), 5, 0.7); }
}
if (bush.count) root.addChild(meshEntity(app, 'Bushes', bush, makeMaterial({ gloss: 0.12 }), { castShadows: false }));
// paddock: team motorhomes behind the pit garages
if (false) {
const pm = new MB(); pm.noHF = true; const len = td.fwd(td.pitFrom, td.pitTo);
let k = 0; for (let j = Math.round(len * 0.2); j < len * 0.8 && k < 10; j += Math.max(8, Math.round(26 / td.ds))) {
const i = td.idx(td.pitFrom + j); if (isNaN(td.pitLat[i])) continue; const sg = Math.sign(td.pitLat[i]);
const p = td.pointAt(i, td.pitLat[i] + sg * 48); if (occAt(td, p[0], p[1]) || !trackClear(td, p[0], p[1], i, 4)) continue;
const t = TEAMS[k % TEAMS.length], y = hfSample(HF_BUILD, p[0], p[1]), yaw = Math.atan2(td.t[i][0], td.t[i][1]);
const c1 = typeof t.c1 === 'string' ? (parseColour(t.c1) || [200, 200, 200]) : t.c1 || [200, 200, 200];
pm.box(p[0], y + 2.4, p[1], 4.5, 4.8, 16, c1, yaw); pm.box(p[0], y + 5.1, p[1], 4.7, 0.3, 16.4, [230, 230, 230], yaw);
const q = td.pointAt(i, td.pitLat[i] + sg * 42); pm.box(q[0], y + 1.6, q[1], 3, 3.2, 12, [235, 235, 238], yaw);
k++;
}
if (pm.count) root.addChild(meshEntity(app, 'Paddock', pm, makeMaterial({ gloss: 0.6, metal: 0.2 }), { castShadows: true }));
}
}

// =====================================================================
//  REAL GRANDSTANDS: built on the real footprints from OpenStreetMap (building=grandstand),
//  tiered seating that faces the track, crowds, roofs on the big ones.
// =====================================================================
function featData(td) {
const id = td && td.def && td.def.id; if (!id || td.def.custom) return null;
const app = pc.Application.getApplication(); if (!app) return null;
const a = app.assets.find('feat-' + id + '.json', 'json');
return a && a.resource ? a.resource : null;
}
function obb2(P) {
let best = null;
for (let i = 0; i < P.length; i++) {
const a = P[i], b = P[(i + 1) % P.length]; let ux = b[0] - a[0], uz = b[1] - a[1]; const L = Math.hypot(ux, uz); if (L < 0.5) continue; ux /= L; uz /= L; const vx = -uz, vz = ux;
let u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9; for (const p of P) { const u = p[0] * ux + p[1] * uz, v = p[0] * vx + p[1] * vz; u0 = Math.min(u0, u); u1 = Math.max(u1, u); v0 = Math.min(v0, v); v1 = Math.max(v1, v); }
const A = (u1 - u0) * (v1 - v0); if (!best || A < best.A) best = { A, ux, uz, vx, vz, u0, u1, v0, v1 };
}
if (best && best.u1 - best.u0 < best.v1 - best.v0) { const b = best; best = { A: b.A, ux: b.vx, uz: b.vz, vx: -b.ux, vz: -b.uz, u0: b.v0, u1: b.v1, v0: -b.u1, v1: -b.u0 }; }
return best;
}
function buildRealStands(app, td, root, FT, blocked) {
const sc = td._sc || 1, r = mulberry32(td.N * 17 + 3);
const g100 = new SpatialGrid(120); for (let i = 0; i < td.N; i += 4) g100.add(td.c[i][0], td.c[i][1], i);
const dT = (x, z) => { let b = 1e9; for (const j of g100.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < b) b = d; } return Math.sqrt(b); };
const mbS = new MB(), mbC = new MB(), mbR = new MB(); mbS.noHF = mbC.noHF = mbR.noHF = true;
const polys = [], SP = [[225, 30, 40], [20, 90, 170], [250, 200, 0], [30, 30, 34], [0, 150, 110]];
for (const S of (FT.stands || [])) {
if (S.stadium && !S.h) continue;
const P = []; for (let i = 0; i < S.p.length; i += 2) P.push([S.p[i] * sc, S.p[i + 1] * sc]);
if (P.length > 2 && Math.hypot(P[0][0] - P[P.length - 1][0], P[0][1] - P[P.length - 1][1]) < 0.6) P.pop();
if (P.length < 3) continue;
let cx = 0, cz = 0; P.forEach(p => { cx += p[0]; cz += p[1]; }); cx /= P.length; cz /= P.length; if (dT(cx, cz) > 450) continue;
const O = obb2(P); if (!O) continue;
const Lu = O.u1 - O.u0; let Dv = O.v1 - O.v0; if (Lu < 6 || Dv < 3) continue; Dv = Math.min(Dv, 48);
const pt = (u, v) => [O.ux * u + O.vx * v, O.uz * u + O.vz * v];
const um = (O.u0 + O.u1) / 2, fA = pt(um, O.v0), fB = pt(um, O.v1);
const front = dT(fA[0], fA[1]) <= dT(fB[0], fB[1]) ? O.v0 : O.v1, dir = front === O.v0 ? 1 : -1;
let shift = 0;
for (let k = 0; k < 18; k++) { let bad = false; for (let s = 0; s <= 8; s++) { const q = pt(O.u0 + Lu * s / 8, front + dir * shift); if (blocked(q[0], q[1], 1.5)) { bad = true; break; } } if (!bad) break; shift += 1.5; }
if (shift >= 27) continue;
polys.push(P);
let g0 = 1e9; for (const p of P) g0 = Math.min(g0, hfSample(HF_BUILD, p[0], p[1])); g0 -= 0.3;
const H = clamp(S.h || Dv * 0.5 + 5, 7, 30), top = H > 11 ? H - 4 : H - 1, v0 = front + dir * shift;
const rows = clamp(Math.round(Dv * 0.92 / 0.85), 4, 48), rd = Dv * 0.92 / rows, rh = (top - 1.3) / rows;
const ux = O.ux, uz = O.uz, vx = O.vx, vz = O.vz, U0 = O.u0, U1 = O.u1;
const W = (u, v, y) => [ux * u + vx * v, g0 + y, uz * u + vz * v];
const sp = SP[Math.floor(r() * SP.length)];
// front wall with a sponsor band
mbS.quad(W(U1, v0, 0), W(U0, v0, 0), W(U0, v0, 1.3), W(U1, v0, 1.3), sp);
const nseg = Math.max(1, Math.round(Lu / 8)), segL = Lu / nseg;
for (let k = 0; k < rows; k++) {
const vA = v0 + dir * k * rd, vB = vA + dir * rd, yA = 1.3 + k * rh, yB = yA + rh;
mbS.quad(W(U0, vA, yA), W(U1, vA, yA), W(U1, vB, yA), W(U0, vB, yA), k % 2 ? [128, 132, 140] : [118, 122, 130]);
const r8 = k % 8;
for (let sgi = 0; sgi < nseg; sgi++) { const ua = U0 + sgi * segL, ub = ua + segL, cu0 = (sgi % 4) * 0.25; mbC.quad(W(ub, vB, yA), W(ua, vB, yA), W(ua, vB, yB), W(ub, vB, yB), [255, 255, 255], [[cu0 + 0.25, (r8 + 1) / 8], [cu0, (r8 + 1) / 8], [cu0, r8 / 8], [cu0 + 0.25, r8 / 8]]); }
}
const vb = v0 + dir * rows * rd;
// back wall, top deck and the two side walls
mbS.quad(W(U0, vb, 0), W(U1, vb, 0), W(U1, vb, top + 0.6), W(U0, vb, top + 0.6), [214, 216, 220]);
for (const u of [U0, U1]) { mbS.quad(W(u, v0, 0), W(u, vb, 0), W(u, vb, top + 0.6), W(u, v0, 1.3), [200, 202, 206]); }
// concourse windows/doors at the back
for (let u = U0 + 4; u < U1 - 3; u += 8) { const q = W(u, vb + dir * 0.05, 2.4); mbS.box(q[0], q[1], q[2], 3, 2.6, 0.1, [50, 60, 72], Math.atan2(ux, uz) + Math.PI / 2); }
// roof on the big stands: canopy, columns, fascia with a sponsor colour
if (H > 10) {
const vr0 = v0 + dir * Math.min(Dv * 0.12, 4), vr1 = vb + dir * 0.6, yR = H;
mbR.quad(W(U0, vr0, yR), W(U1, vr0, yR), W(U1, vr1, yR + 0.6), W(U0, vr1, yR + 0.6), [236, 238, 240]);
mbR.quad(W(U1, vr0, yR - 0.05), W(U0, vr0, yR - 0.05), W(U0, vr1, yR + 0.55), W(U1, vr1, yR + 0.55), [190, 194, 200]);
mbR.quad(W(U1, vr0, yR - 1.1), W(U0, vr0, yR - 1.1), W(U0, vr0, yR), W(U1, vr0, yR), sp);
for (let u = U0 + 1; u <= U1 - 1; u += Math.max(10, Lu / Math.ceil(Lu / 14))) { const a = W(u, vb + dir * 0.3, 0), b = W(u, vb + dir * 0.3, yR + 0.5); mbR.tube(a, b, 0.32, [200, 202, 208], 6); const c = W(u, vr0 + dir * 1, yR - 0.2); mbR.tube(b, c, 0.18, [200, 202, 208], 5); }
}
addOccluder(td, P, g0, g0 + H + 1);
}
if (mbS.count) root.addChild(meshEntity(app, 'Real Grandstands', mbS, makeMaterial({ gloss: 0.3 }), { castShadows: true }));
if (mbC.count) root.addChild(meshEntity(app, 'Grandstand Crowd', mbC, makeMaterial({ map: texCrowd(app), gloss: 0.1 }), { uv: true }));
if (mbR.count) root.addChild(meshEntity(app, 'Grandstand Roofs', mbR, makeMaterial({ gloss: 0.55, metal: 0.25 }), { castShadows: true }));
return polys;
}

// real car parks (OpenStreetMap amenity=parking): asphalt with painted bays and aisles
function buildParking(app, td, root, FT, blocked) {
const sc = td._sc || 1, am = new MB(), lm = new MB(); am.noHF = lm.noHF = true; let n = 0;
for (const L of (FT.parking || [])) {
const P = []; for (let i = 0; i < L.p.length; i += 2) P.push([L.p[i] * sc, L.p[i + 1] * sc]);
if (P.length < 3) continue; const O = obb2(P); if (!O) continue;
if ((O.u1 - O.u0) * (O.v1 - O.v0) > 90000) continue;
const W = (u, v) => [O.ux * u + O.vx * v, O.uz * u + O.vz * v];
const pat = [5, 5, 6.5], pl = 16.5;
for (let v = O.v0; v < O.v1; v += 0) {
const k = Math.round((v - O.v0) / pl * 3) % 3, dv = pat[(((Math.floor((v - O.v0 + 0.01) / pl) * 3) + (k)) % 3 + 3) % 3];
const slot = (() => { const m = (v - O.v0) % pl; return m < 4.99 ? 0 : m < 9.99 ? 1 : 2; })(), d = slot === 2 ? 6.5 : 5;
for (let u = O.u0; u < O.u1; u += 2.5) {
const c = W(u + 1.25, v + d / 2); if (!pointInPoly(c[0], c[1], P) || blocked(c[0], c[1], 1) || occAt(td, c[0], c[1])) continue;
const p0 = W(u, v), p1 = W(u + 2.5, v), p2 = W(u + 2.5, v + d), p3 = W(u, v + d);
const y = q => hfSample(HF_BUILD, q[0], q[1]) + 0.1;
am.quad([p0[0], y(p0), p0[1]], [p3[0], y(p3), p3[1]], [p2[0], y(p2), p2[1]], [p1[0], y(p1), p1[1]], [46, 46, 48]); n++;
if (slot !== 2) { const a = W(u, v + 0.3), b = W(u, v + d - 0.3), ex = O.ux * 0.06, ez = O.uz * 0.06, ya = y(a) + 0.02, yb = y(b) + 0.02; lm.quad([a[0] - ex, ya, a[1] - ez], [b[0] - ex, yb, b[1] - ez], [b[0] + ex, yb, b[1] + ez], [a[0] + ex, ya, a[1] + ez], [225, 225, 220]); }
}
v += d;
}
}
if (am.count) root.addChild(meshEntity(app, 'Car Parks', am, makeMaterial({ gloss: 0.15 })));
if (lm.count) root.addChild(meshEntity(app, 'Car Park Lines', lm, makeMaterial({ gloss: 0.2 })));
return n;
}

// pavement for street circuits: grey paving slabs, kerbstones, drain covers (one 40 m tile)
function texPaving(app) {
if (texPaving.t) return texPaving.t;
const S = 1024, cv = document.createElement('canvas'); cv.width = cv.height = S; const x = cv.getContext('2d'), r = mulberry32(91);
x.fillStyle = '#a7a59f'; x.fillRect(0, 0, S, S);
const n = 40, c = S / n; // 1 m slabs
for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const v = 150 + Math.floor(r() * 26); x.fillStyle = 'rgb(' + v + ',' + (v - 2) + ',' + (v - 6) + ')'; x.fillRect(i * c + 1, j * c + 1, c - 2, c - 2); }
for (let k = 0; k < 900; k++) { x.fillStyle = 'rgba(60,60,60,' + (r() * 0.12) + ')'; x.fillRect(r() * S, r() * S, 2 + r() * 6, 2 + r() * 6); }
for (let k = 0; k < 6; k++) { x.fillStyle = '#55565a'; x.fillRect(r() * S, r() * S, c * 0.8, c * 0.8); }
const t = new pc.Texture(app.graphicsDevice, { width: S, height: S, mipmaps: true, addressU: pc.ADDRESS_REPEAT, addressV: pc.ADDRESS_REPEAT, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR }); t.anisotropy = 8; t.setSource(cv); return (texPaving.t = t);
}

// yachts moored in the real harbour/sea next to the circuit (Monaco, Abu Dhabi, Miami, Jeddah, Baku...)
function buildYachts(app, td, root, OD, seaY, blocked) {
const sc = td._sc || 1, r = mulberry32(td.N * 7 + 11), mb = new MB(); mb.noHF = true; let n = 0;
const tg = new SpatialGrid(100); for (let i = 0; i < td.N; i += 3) tg.add(td.c[i][0], td.c[i][1], i);
const nearI = (x, z) => { let b = 1e9, bi = -1; for (const j of tg.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < b) { b = d; bi = j; } } return [Math.sqrt(b), bi]; };
const placed = new SpatialGrid(30), polys = [];
for (const S of OD.sea || []) { const P = []; for (let i = 0; i < S.p.length; i += 2) P.push([S.p[i] * sc, S.p[i + 1] * sc]); if (P.length >= 3) polys.push(P); }
if (!polys.length) return 0;
let bx0 = 1e9, bx1 = -1e9, bz0 = 1e9, bz1 = -1e9; for (const c of td.c) { bx0 = Math.min(bx0, c[0]); bx1 = Math.max(bx1, c[0]); bz0 = Math.min(bz0, c[1]); bz1 = Math.max(bz1, c[1]); }
bx0 -= 300; bx1 += 300; bz0 -= 300; bz1 += 300;
for (let t = 0; t < 26000 && n < 260; t++) {
const x = bx0 + r() * (bx1 - bx0), z = bz0 + r() * (bz1 - bz0);
const [d, j] = nearI(x, z); if (j < 0 || d > 320 || d < td.hw + 14) continue;
let inS = false; for (const P of polys) if (pointInPoly(x, z, P)) { inS = true; break; } if (!inS) continue;
// only in sheltered water (a harbour or marina), never on the open coast
let shel = 0; for (let k = 0; k < 8; k++) { const ax = Math.cos(k * Math.PI / 4), az = Math.sin(k * Math.PI / 4); for (let s = 25; s <= 380; s += 25) { const qx = x + ax * s, qz = z + az * s; let w = false; for (const P of polys) if (pointInPoly(qx, qz, P)) { w = true; break; } if (!w) { shel++; break; } } } if (shel < 6) continue;
const L = d < 140 ? 16 + r() * 22 : 12 + r() * 40, Wd = L * 0.24;
let ok = true;
for (const o of placed.near(x, z)) { if (Math.hypot(o[0] - x, o[1] - z) < (o[2] + L) * 0.36) { ok = false; break; } } if (!ok) continue;
// the bow must stay in the water too
const c = td.c[j]; let hx = c[0] - x, hz = c[1] - z; const hl = Math.hypot(hx, hz) || 1; hx /= hl; hz /= hl;
const a0 = Math.atan2(hx, hz) + (r() - 0.5) * 0.25 + (d > 160 ? (r() - 0.5) * 2.5 : 0);
const fx = Math.sin(a0), fz = Math.cos(a0); let inB = false; for (const P of polys) if (pointInPoly(x - fx * L * 0.55, z - fz * L * 0.55, P) && pointInPoly(x + fx * L * 0.5, z + fz * L * 0.5, P)) { inB = true; break; } if (!inB) continue;
placed.add(x, z, [x, z, L]); n++;
const y = seaY; const big = L > 30;
mb.box(x, y + 0.9, z, Wd, 2.2, L, [246, 246, 244], a0);                       // hull
mb.box(x - fx * L * 0.47, y + 0.9, z - fz * L * 0.47, Wd * 0.62, 2.1, L * 0.12, [240, 240, 238], a0); // bow taper
mb.box(x, y + 0.25, z, Wd * 1.01, 0.3, L * 1.0, [30, 40, 60], a0);          // boot stripe
mb.box(x + fx * L * 0.06, y + 3.0, z + fz * L * 0.06, Wd * 0.8, 2.0, L * 0.55, [250, 250, 250], a0); // deck house
mb.box(x + fx * L * 0.06, y + 3.0, z + fz * L * 0.06, Wd * 0.82, 0.7, L * 0.5, [40, 52, 66], a0);   // windows
if (big) { mb.box(x + fx * L * 0.12, y + 4.9, z + fz * L * 0.12, Wd * 0.65, 1.8, L * 0.32, [248, 248, 248], a0); mb.box(x + fx * L * 0.12, y + 4.9, z + fz * L * 0.12, Wd * 0.67, 0.6, L * 0.28, [36, 46, 60], a0); }
mb.box(x - fx * L * 0.42, y + 2.1, z - fz * L * 0.42, Wd * 0.7, 0.12, L * 0.14, [176, 140, 98], a0); // teak foredeck
}
if (mb.count) root.addChild(meshEntity(app, 'Yachts', mb, makeMaterial({ gloss: 0.6 }), { castShadows: true }));
return n;
}

// tree impostors (two crossed cards) for dense woodland further from the track: real forest density, cheap to draw
function texTreeCards(app) {
if (texTreeCards.t) return texTreeCards.t;
const t = canvasTex(app, 512, 256, (g, w, h) => {
g.clearRect(0, 0, w, h); const r = mulberry32(5);
// left: broadleaf crown on a trunk
g.fillStyle = '#6b4f36'; g.fillRect(122, 150, 12, 106);
for (let k = 0; k < 260; k++) { const a = r() * Math.PI * 2, d = Math.sqrt(r()) * 100, x = 128 + Math.cos(a) * d * 1.05, y = 110 + Math.sin(a) * d * 0.95, s = 10 + r() * 16, v = 150 + r() * 105 | 0; g.fillStyle = 'rgb(' + (v * 0.78 | 0) + ',' + v + ',' + (v * 0.62 | 0) + ')'; g.beginPath(); g.arc(x, y, s, 0, Math.PI * 2); g.fill(); }
// right: conifer
g.fillStyle = '#5a4030'; g.fillRect(380, 200, 8, 56);
for (let k = 0; k < 9; k++) { const y0 = 20 + k * 22, wd = 18 + k * 11, v = 150 + r() * 80 | 0; g.fillStyle = 'rgb(' + (v * 0.7 | 0) + ',' + v + ',' + (v * 0.7 | 0) + ')'; g.beginPath(); g.moveTo(384, y0 - 18); g.lineTo(384 + wd, y0 + 34); g.lineTo(384 - wd, y0 + 34); g.closePath(); g.fill(); }
});
return (texTreeCards.t = t);
}
function treeCard(mb, x, y, z, h, w, col, conifer, rot) {
const u0 = conifer ? 0.5 : 0, u1 = conifer ? 1 : 0.5;
for (let k = 0; k < 2; k++) { const a = rot + k * Math.PI / 2, dx = Math.cos(a) * w / 2, dz = Math.sin(a) * w / 2;
mb.quad([x - dx, y, z - dz], [x + dx, y, z + dz], [x + dx, y + h, z + dz], [x - dx, y + h, z - dz], col, [[u0, 1], [u1, 1], [u1, 0], [u0, 0]]); }
}

// observation wheels (Singapore Flyer and friends): the map stores them as a thin tall "building"
function buildObsWheel(mb, x, y0, z, ux, uz, R) {
const yc = y0 + R + 8, P = (a, r) => [x + ux * Math.cos(a) * r, yc + Math.sin(a) * r, z + uz * Math.cos(a) * r], nx = -uz, nz = ux;
for (let k = 0; k < 48; k++) { const a0 = k / 48 * Math.PI * 2, a1 = (k + 1) / 48 * Math.PI * 2;
for (const off of [-2.2, 2.2]) { const A = P(a0, R), B = P(a1, R); mb.tube([A[0] + nx * off, A[1], A[2] + nz * off], [B[0] + nx * off, B[1], B[2] + nz * off], 0.7, [236, 238, 242], 5); }
if (k % 2 === 0) { const A = P(a0, R); mb.tube([x, yc, z], A, 0.18, [200, 204, 210], 4); }
if (k % 2 === 0) { const A = P(a0, R + 3.2); mb.box(A[0], A[1] - 1.5, A[2], 3.6, 3.2, 6.5, [210, 236, 248], Math.atan2(ux, uz)); }
}
for (const sg of [-1, 1]) { mb.tube([x + ux * R * 0.42 * sg + nx * 6, y0, z + uz * R * 0.42 * sg + nz * 6], [x, yc, z], 1.6, [210, 212, 218], 6); mb.tube([x + ux * R * 0.42 * sg - nx * 6, y0, z + uz * R * 0.42 * sg - nz * 6], [x, yc, z], 1.6, [210, 212, 218], 6); }
mb.box(x, y0 + 4, z, R * 1.1, 8, 26, [196, 200, 206], Math.atan2(ux, uz));
}

// street circuits: a pavement strip right behind the barriers (instead of square blocks of paving)
function buildSidewalks(app, td, root) {
const mb = new MB(); mb.noHF = true; const st = Math.max(1, Math.round(3 / td.ds));
for (let s = 0; s < 2; s++) { const sg = s === 0 ? 1 : -1;
for (let i = 0; i < td.N; i += st) { const j = td.idx(i + st);
if (td.pitLat && (!isNaN(td.pitLat[i]) || !isNaN(td.pitLat[j])) && Math.sign(td.pitLat[i] || td.pitLat[j]) === sg) continue;
const a0 = td.wallOff[s][i] + 0.5, b0 = td.wallOff[s][j] + 0.5, a1 = a0 + 6.5, b1 = b0 + 6.5;
const P = (k, o) => td.pointAt(k, sg * o); const p0 = P(i, a0), p1 = P(j, b0), p2 = P(j, b1), p3 = P(i, a1);
if (!trackClear(td, p3[0], p3[1], i, 1) || !trackClear(td, p2[0], p2[1], j, 1)) continue;
const y = p => hfSample(HF_BUILD, p[0], p[1]) + 0.07;
const L0 = (td.s ? 0 : 0); const u = (i * td.ds) / 4;
const v = [[p0[0], y(p0), p0[1]], [p1[0], y(p1), p1[1]], [p2[0], y(p2), p2[1]], [p3[0], y(p3), p3[1]]];
const uv = [[0, u], [0, u + st * td.ds / 4], [1.6, u + st * td.ds / 4], [1.6, u]];
if (sg > 0) mb.quad(v[0], v[1], v[2], v[3], [255, 255, 255], uv); else mb.quad(v[3], v[2], v[1], v[0], [255, 255, 255], [uv[3], uv[2], uv[1], uv[0]]);
} }
if (mb.count) { const m = makeMaterial({ map: texPaving(app), gloss: 0.12 }); m.diffuseMapTiling = new pc.Vec2(0.1, 0.1); m.update(); root.addChild(meshEntity(app, 'Sidewalks', mb, m, { uv: true })); }
}

// individually mapped trees and tree rows (OpenStreetMap natural=tree / tree_row): streamed in after the track loads
function loadRealTrees(app, td, root, style, leaf, seaY) {
const id = td && td.def && td.def.id; if (!id || td.def.custom) return;
const a = app.assets.find('trees-' + id + '.json', 'json'); if (!a) return;
const build = () => {
if (!a.resource || !root.parent) { console.log('[trees] skip', !!a.resource, !!root.parent); return; }
const R = a.resource, sc = td._sc || 1, r = mulberry32(td.N * 5 + 1);
const grid = new SpatialGrid(60); for (let i = 0; i < td.N; i += 2) grid.add(td.c[i][0], td.c[i][1], i);
const nearT = (x, z) => { let b = 1e9, bi = -1; for (const j of grid.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < b) { b = d; bi = j; } } return [Math.sqrt(b), bi]; };
const pts = []; const T = R.t || []; for (let i = 0; i < T.length; i += 2) pts.push([T[i] * sc, T[i + 1] * sc]);
for (const row of R.r || []) { for (let i = 0; i + 3 < row.length; i += 2) { const ax = row[i] * sc, az = row[i + 1] * sc, bx = row[i + 2] * sc, bz = row[i + 3] * sc, L = Math.hypot(bx - ax, bz - az), n = Math.max(1, Math.round(L / 8)); for (let k = 0; k < n; k++) pts.push([ax + (bx - ax) * k / n, az + (bz - az) * k / n]); } }
const near = new MB(), far = new MB(); near.noHF = far.noHF = true; let nn = 0, nf = 0;
for (const [x, z] of pts) {
const [d, j] = nearT(x, z); if (d > 120 && grid.near(x, z).length === 0) { /* far from the track: cards only */ }
if (j >= 0) { const wo = Math.max(td.wallOff[0][j], td.wallOff[1][j]); if (d < wo + 3.5) continue; if (td.pitLat && !isNaN(td.pitLat[j]) && d < Math.abs(td.pitLat[j]) + 12) continue; }
if (occAt(td, x, z)) continue;
const y = hfSample(HF_BUILD, x, z) - 0.2; if (seaY != null && y < seaY + 0.3) continue;
const h = 7 + r() * 9, rad = 1.8 + r() * 2.2, col = leaf[Math.floor(r() * leaf.length)];
const dd = j >= 0 ? d : 999;
if (dd > 140) { if (nf >= 16000) continue; nf++; if (style === 'palm') { far.tube ? 0 : 0; } treeCard(far, x, y, z, h, h * (style === 'conifer' ? 0.55 : 0.85), col.map(v => Math.min(255, v * 0.82 | 0)), style === 'conifer', r() * 3); continue; }
if (nn >= 5000) continue; nn++;
if (style === 'palm') { near.tube([x, y, z], [x + (r() - 0.5), y + h, z + (r() - 0.5)], 0.2, [120, 96, 70], 5); for (let f = 0; f < 7; f++) { const an = f / 7 * Math.PI * 2 + r(), L = 3 + r() * 1.3; near.tri([x, y + h + 0.3, z], [x + Math.cos(an) * L - Math.sin(an) * 0.5, y + h - 1.3, z + Math.sin(an) * L + Math.cos(an) * 0.5], [x + Math.cos(an) * L + Math.sin(an) * 0.5, y + h - 1.3, z + Math.sin(an) * L - Math.cos(an) * 0.5], [70, 120, 50]); } continue; }
near.box(x, y + h * 0.2, z, 0.35, h * 0.4, 0.35, [86, 64, 44]);
if (style === 'conifer') { const seg = 7; for (const [f0, f1, rr] of [[0.25, 0.75, 1], [0.5, 1.02, 0.7]]) for (let s = 0; s < seg; s++) { const a0 = s / seg * Math.PI * 2, a1 = (s + 1) / seg * Math.PI * 2; near.tri([x, y + h * f1, z], [x + Math.cos(a1) * rad * rr, y + h * f0, z + Math.sin(a1) * rad * rr], [x + Math.cos(a0) * rad * rr, y + h * f0, z + Math.sin(a0) * rad * rr], col); } }
else { near.sphere(x, y + h * 0.62, z, rad * 1.2, col, 6, 0.85); near.sphere(x + rad * 0.4, y + h * 0.72, z - rad * 0.3, rad * 0.8, col.map(v => Math.min(255, v + 12)), 5, 0.85); }
}
if (near.count) root.addChild(meshEntity(app, 'Mapped Trees', near, makeMaterial({ gloss: 0.1 }), { castShadows: true }));
if (far.count) { const cm = makeMaterial({ map: texTreeCards(app), gloss: 0.05 }); cm.opacityMap = cm.diffuseMap; cm.opacityMapChannel = 'a'; cm.alphaTest = 0.45; cm.update(); root.addChild(meshEntity(app, 'Mapped Tree Cards', far, cm, { uv: true })); }
td.mappedTrees = [nn, nf]; console.log('[trees] built', nn, nf);
};
if (a.loaded && a.resource) setTimeout(build, 30); else { a.once('load', () => setTimeout(build, 30)); app.assets.load(a); } // after the scenery is in the scene
}

// where the satellite image shows real tree cover: woods from the map are only planted where it is actually green
function satVeg(app, td) {
return new Promise(res => {
try {
const id = td && td.def && td.def.id, OD = osmData(td); if (!id || !OD || !OD.grid) return res(null);
const a = app.assets.find('sat-' + id + '.json', 'json'); if (!a) return res(null);
const go = () => { const R = a.resource; if (!R || !R.img) return res(null); const img = new Image(); img.onload = () => { try {
const W = Math.min(1024, img.width), H = Math.round(img.height * W / img.width), cv = document.createElement('canvas'); cv.width = W; cv.height = H; const x = cv.getContext('2d'); x.drawImage(img, 0, 0, W, H); const d = x.getImageData(0, 0, W, H).data;
const G = OD.grid, sc = td._sc || 1, SX = G.x0 * sc, SZ = G.z0 * sc, SW = (G.nx - 1) * G.cell * sc, SH = (G.nz - 1) * G.cell * sc;
res((px, pz) => { const u = Math.floor((px - SX) / SW * W), v = Math.floor((pz - SZ) / SH * H); if (u < 0 || v < 0 || u >= W || v >= H) return true; let g = 0, rr = 0, b = 0; for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const uu = Math.min(W - 1, Math.max(0, u + dx)), vv = Math.min(H - 1, Math.max(0, v + dy)), k = (vv * W + uu) * 4; rr += d[k]; g += d[k + 1]; b += d[k + 2]; } rr /= 9; g /= 9; b /= 9; const lum = 0.3 * rr + 0.59 * g + 0.11 * b; return g > rr * 1.04 && g >= b * 0.95 && lum < 150; });
} catch (e) { res(null); } }; img.onerror = () => res(null); img.src = R.img; };
if (a.loaded && a.resource) go(); else { a.once('load', go); a.once('error', () => res(null)); app.assets.load(a); }
setTimeout(() => res(null), 12000);
} catch (e) { res(null); }
});
}

// round landmarks from the map footprint: domes/spheres (Las Vegas Sphere) and needle towers (Stratosphere, TV towers)
const LANDMARK_MB = { sph: null, tow: null };
function roundLandmark(P, base, h, m) {
if (P.length < 8) return false; let A = 0, L = 0, cx = 0, cz = 0; for (let k = 0; k < P.length; k++) { const p = P[k], q = P[(k + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; L += Math.hypot(q[0] - p[0], q[1] - p[1]); cx += p[0]; cz += p[1]; } A = Math.abs(A / 2); cx /= P.length; cz /= P.length;
const iso = 4 * Math.PI * A / (L * L), D = 2 * Math.sqrt(A / Math.PI); if (iso < 0.85 || D < 12) return false; if (!h) { if (D > 60 && iso > 0.9) h = D * 0.22; else return false; }
if (D > 80 && h > 60 && h < D * 1.1 && !(m > 0)) { // a dome / sphere
const R = Math.min(D / 2, h * 0.75), mb = LANDMARK_MB.sph; mb.sphere(cx, base + h - R, cz, R, [40, 48, 64], 24, 1); return true; }
if (D > 60 && iso > 0.9 && h > 12 && h <= D * 0.6 && !(m > 0)) { // a low dome (arenas such as Palacio de los Deportes)
const r2 = D / 2, R = (h * h + r2 * r2) / (2 * h), y0 = base + h - R, mb = LANDMARK_MB.tow, seg = 28, rings = 7;
for (let k = 0; k < rings; k++) { const a0 = Math.acos(Math.min(1, (base - y0 + k * h / rings) / R)), a1 = Math.acos(Math.min(1, (base - y0 + (k + 1) * h / rings) / R)); for (let s = 0; s < seg; s++) { const t0 = s / seg * Math.PI * 2, t1 = (s + 1) / seg * Math.PI * 2, P_ = (a, t) => [cx + Math.sin(a) * R * Math.cos(t), y0 + Math.cos(a) * R, cz + Math.sin(a) * R * Math.sin(t)]; mb.quad(P_(a0, t0), P_(a0, t1), P_(a1, t1), P_(a1, t0), k % 2 ? [128, 176, 158] : [118, 168, 150]); } }
return true; }
if (h > D * 4 && h > 120) { // a needle tower with a pod on top
const mb = LANDMARK_MB.tow; mb.tube([cx, base, cz], [cx, base + h * 0.86, cz], Math.max(4, D * 0.16), [214, 210, 202], 10); mb.tube([cx, base + h * 0.78, cz], [cx, base + h * 0.86, cz], D * 0.5, [190, 196, 204], 16); mb.tube([cx, base + h * 0.86, cz], [cx, base + h, cz], 1.2, [220, 70, 60], 6); return true; }
return false;
}

// stadiums (Hard Rock Stadium, Foro Sol, ...): a real bowl on the real footprint, with seats, fans, a pitch and a canopy
function buildStadiums(app, td, root, FT, OD, skipB) {
const sc = td._sc || 1, ms = new MB(), mc = new MB(), mr = new MB(); ms.noHF = mc.noHF = mr.noHF = true; let n = 0;
const tg = new SpatialGrid(200); for (let i = 0; i < td.N; i += 6) tg.add(td.c[i][0], td.c[i][1], i);
for (const S of FT.stands || []) {
if (!S.stadium) continue; const P = []; for (let i = 0; i < S.p.length; i += 2) P.push([S.p[i] * sc, S.p[i + 1] * sc]);
if (P.length > 3 && Math.hypot(P[0][0] - P[P.length - 1][0], P[0][1] - P[P.length - 1][1]) < 0.6) P.pop(); if (P.length < 4) continue;
let A = 0, cx = 0, cz = 0; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; cx += p[0]; cz += p[1]; } A = Math.abs(A / 2); cx /= P.length; cz /= P.length; if (A < 9000) continue;
let near = false; for (const j of tg.near(cx, cz)) { near = true; break; } if (!near) { let b = 1e9; for (let i = 0; i < td.N; i += 8) b = Math.min(b, Math.hypot(td.c[i][0] - cx, td.c[i][1] - cz)); if (b > 1500) continue; }
// densify the outline so the bowl is smooth
const Q = []; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length], L = Math.hypot(q[0] - p[0], q[1] - p[1]), k = Math.max(1, Math.round(L / 12)); for (let s = 0; s < k; s++) Q.push([p[0] + (q[0] - p[0]) * s / k, p[1] + (q[1] - p[1]) * s / k]); }
let g0 = 1e9; for (const p of Q) g0 = Math.min(g0, hfSample(HF_BUILD, p[0], p[1])); g0 -= 0.3;
const H = clamp(S.h || Math.sqrt(A) * 0.16, 18, 55), inner = 0.58, rows = 10;
const at = (p, f) => [cx + (p[0] - cx) * f, cz + (p[1] - cz) * f];
for (let i = 0; i < Q.length; i++) {
const a = Q[i], b = Q[(i + 1) % Q.length];
ms.quad([b[0], g0, b[1]], [a[0], g0, a[1]], [a[0], g0 + H, a[1]], [b[0], g0 + H, b[1]], i % 2 ? [214, 216, 220] : [204, 206, 212]); // outer facade
for (let k = 0; k < rows; k++) { const f0 = inner + (1 - inner) * k / rows, f1 = inner + (1 - inner) * (k + 1) / rows, y0 = g0 + 2 + (H - 6) * k / rows, y1 = g0 + 2 + (H - 6) * (k + 1) / rows;
const a0 = at(a, f0), b0 = at(b, f0), a1 = at(a, f1), b1 = at(b, f1); const cu = (i % 4) * 0.25, r8 = k % 8;
mc.quad([a0[0], y0, a0[1]], [b0[0], y0, b0[1]], [b1[0], y1, b1[1]], [a1[0], y1, a1[1]], [255, 255, 255], [[cu, (r8 + 1) / 8], [cu + 0.25, (r8 + 1) / 8], [cu + 0.25, r8 / 8], [cu, r8 / 8]]); }
const ar = at(a, 0.8), br = at(b, 0.8); mr.quad([ar[0], g0 + H + 2, ar[1]], [br[0], g0 + H + 2, br[1]], [b[0], g0 + H + 1, b[1]], [a[0], g0 + H + 1, a[1]], [240, 240, 238]); // canopy
const ai = at(a, inner), bi = at(b, inner); ms.quad([ai[0], g0 + 0.1, ai[1]], [bi[0], g0 + 0.1, bi[1]], [bi[0], g0 + 2, bi[1]], [ai[0], g0 + 2, ai[1]], [60, 66, 80]);
}
// the pitch
const PI_ = Q.map(p => at(p, inner)), T = earcut2(PI_), s0 = ms.count; for (const p of PI_) ms._v(p[0], g0 + 0.15, p[1], 0, 1, 0, [52, 128, 56], 0, 0); for (let i = 0; i < T.length; i += 3) ms.i.push(s0 + T[i], s0 + T[i + 2], s0 + T[i + 1]);
// masts on the big canopies
if (A > 25000) for (let k = 0; k < 4; k++) { const p = Q[Math.floor((k + 0.5) / 4 * Q.length)], m = at(p, 0.9); mr.tube([m[0], g0 + H, m[1]], [m[0], g0 + H + 26, m[1]], 0.8, [236, 236, 236], 6); }
addOccluder(td, Q, g0, g0 + H + 2);
for (const B of OD.b) { let bx = 0, bz = 0; const nn = B.p.length / 2; for (let i = 0; i < B.p.length; i += 2) { bx += B.p[i] * 0.5 * sc; bz += B.p[i + 1] * 0.5 * sc; } if (pointInPoly(bx / nn, bz / nn, P)) skipB.add(B); }
n++;
}
if (ms.count) root.addChild(meshEntity(app, 'Stadiums', ms, makeMaterial({ gloss: 0.3 }), { castShadows: true }));
if (mc.count) root.addChild(meshEntity(app, 'Stadium Crowd', mc, makeMaterial({ map: texCrowd(app), gloss: 0.1 }), { uv: true }));
if (mr.count) root.addChild(meshEntity(app, 'Stadium Roofs', mr, makeMaterial({ gloss: 0.5 }), { castShadows: true }));
return n;
}

// towers mapped as points (observation towers like COTA's, radio masts, bell towers, timing towers)
function buildPointTowers(app, td, root, FT, blocked) {
const sc = td._sc || 1, mb = new MB(); mb.noHF = true; let n = 0;
for (const T of FT.towers || []) {
if (T.p.length !== 2) continue; const x = T.p[0] * sc, z = T.p[1] * sc; if (blocked(x, z, 3) || occAt(td, x, z)) continue;
const y = hfSample(HF_BUILD, x, z) - 0.3, tt = T.tt || '';
{ const R = tt === 'observation' ? 10 : 4; addOccluder(td, [[x - R, z - R], [x + R, z - R], [x + R, z + R], [x - R, z + R]], y, y + (T.h || 40)); } // the map's building outline of the same tower is not drawn twice
if (tt === 'observation') { const h = T.h || 60; mb.tube([x, y, z], [x, y + h * 0.88, z], 2.6, [214, 216, 220], 10); mb.tube([x, y + h * 0.74, z], [x, y + h * 0.84, z], 9, [230, 232, 236], 16); mb.tube([x, y + h * 0.735, z], [x, y + h * 0.745, z], 9.4, [40, 50, 64], 16);
for (let k = 0; k < 12; k++) { const a = k / 12 * Math.PI * 2; mb.tube([x, y + h, z], [x + Math.cos(a) * 14, y + h * 0.5, z + Math.sin(a) * 14], 0.35, [200, 40, 40], 4); } // the red cable canopy
} else if (tt === 'communication') { const h = T.h || 45; mb.tube([x, y, z], [x, y + h, z], 0.7, [230, 230, 230], 6); for (let k = 1; k < 6; k++) mb.tube([x, y + h * k / 6, z], [x, y + h * k / 6 + h / 12, z], 0.85, [210, 40, 40], 6); for (const [dx, dz] of [[6, 0], [-3, 5], [-3, -5]]) mb.tube([x, y + h * 0.7, z], [x + dx, y, z + dz], 0.06, [160, 160, 160], 3);
} else if (tt === 'bell_tower') { const h = T.h || 26; mb.box(x, y + h * 0.42, z, 5.5, h * 0.84, 5.5, [206, 190, 166]); const top = y + h * 0.84; mb.tri([x - 2.9, top, z - 2.9], [x + 2.9, top, z - 2.9], [x, y + h, z], [150, 80, 60]); mb.tri([x + 2.9, top, z - 2.9], [x + 2.9, top, z + 2.9], [x, y + h, z], [140, 74, 56]); mb.tri([x + 2.9, top, z + 2.9], [x - 2.9, top, z + 2.9], [x, y + h, z], [150, 80, 60]); mb.tri([x - 2.9, top, z + 2.9], [x - 2.9, top, z - 2.9], [x, y + h, z], [140, 74, 56]);
} else { const h = T.h || 18; mb.box(x, y + h * 0.45, z, 6, h * 0.9, 6, [220, 222, 226]); mb.box(x, y + h * 0.95, z, 8, h * 0.1, 8, [60, 70, 84]); }
n++;
}
if (mb.count) root.addChild(meshEntity(app, 'Mapped Towers', mb, makeMaterial({ gloss: 0.4 }), { castShadows: true }));
return n;
}

// real elevation change of each circuit (metres, lowest to highest point), used to clean up the raw terrain data
const ELEV_RANGE = { bahrain: 15, jeddah: 4, melbourne: 3, suzuka: 40, shanghai: 7, miami: 3, monaco: 42, barcelona: 30, montreal: 5, redbullring: 65, silverstone: 11, spa: 102, hungaroring: 35, zandvoort: 9, monza: 13, madrid: 30, baku: 28, singapore: 4, cota: 40, mexico: 5, interlagos: 43, lasvegas: 6, lusail: 6, yasmarina: 6 };
// the raw height samples include buildings, bridges and noise: drop the spikes, smooth, and match the real total climb
function cleanElev(E, target) {
const n = E.length; let h = E.map(e => e[1]);
h = h.map((_, i) => { const w = []; for (let k = -2; k <= 2; k++) w.push(h[(i + k + n) % n]); w.sort((a, b) => a - b); return w[2]; });
for (let pass = 0; pass < 3; pass++) h = h.map((_, i) => (h[(i - 1 + n) % n] + 2 * h[i] + h[(i + 1) % n]) / 4);
if (target) { const mn = Math.min(...h), mx = Math.max(...h), r = mx - mn; if (r > 0.3) { const s = target / r; if (s < 0.9 || s > 1.12) { const h0 = h[0]; h = h.map(v => (v - h0) * s); } } }
return E.map((e, i) => [e[0], h[i]]);
}

// =====================================================================
//  REAL TUNNELS AND BRIDGES (OpenStreetMap: roads tagged tunnel / bridge along and across the circuit)
// =====================================================================
function tunBri(td) { const id = td && td.def && td.def.id; if (!id || td.def.custom) return null; const app = pc.Application.getApplication(); const a = app && app.assets.find('tun-' + id + '.json', 'json'); return a && a.resource ? a.resource : null; }
function tunnelRuns(td) {
const R = tunBri(td); if (!R || !R.t || !R.t.length) return [];
const sc = td._sc || 1, mark = new Uint8Array(td.N), grid = new SpatialGrid(20); for (let i = 0; i < td.N; i++) grid.add(td.c[i][0], td.c[i][1], i);
for (const T of R.t) { if (!/^(raceway|motorway|trunk|primary|secondary|tertiary|minor)$/.test(T.c)) continue; // metro lines and footpaths under the street are not the circuit
const P = []; for (let k = 0; k < T.p.length; k += 2) P.push([T.p[k] * sc, T.p[k + 1] * sc]); const tol = T.c === 'raceway' ? 10 : 9;
for (let k = 0; k < P.length - 1; k++) { const a = P[k], b = P[k + 1], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 1) continue; const ux = (b[0] - a[0]) / L, uz = (b[1] - a[1]) / L, n = Math.ceil(L / 2);
for (let s = 0; s <= n; s++) { const x = a[0] + (b[0] - a[0]) * s / n, z = a[1] + (b[1] - a[1]) * s / n; for (const j of grid.near(x, z)) { const c = td.c[j]; if ((c[0] - x) ** 2 + (c[1] - z) ** 2 > tol * tol) continue; const t = td.t[j]; if (Math.abs(t[0] * ux + t[1] * uz) < 0.85) continue; mark[j] = 1; } } } }
const gap = Math.round(32 / td.ds); for (let i = 0; i < td.N; i++) if (mark[i]) for (let k = 1; k <= gap; k++) if (mark[td.idx(i + k)]) { for (let q = 1; q < k; q++) mark[td.idx(i + q)] = 2; break; }
let s0 = -1; for (let i = 0; i < td.N; i++) if (!mark[i]) { s0 = i; break; } if (s0 < 0) return [];
const runs = []; let st = -1; for (let k = 1; k <= td.N; k++) { const i = td.idx(s0 + k); if (mark[i] && st < 0) st = i; if (!mark[i] && st >= 0) { const len = td.fwd(st, i); if (len * td.ds >= 45) runs.push({ i0: st, n: len }); st = -1; } }
return runs;
}
function buildTunnelsBridges(app, td, root, OD) {
const runs = td.tunnelRuns = tunnelRuns(td); const tb = new MB(), gl = new MB(), br = new MB(); tb.noHF = gl.noHF = br.noHF = true; const wo = td.wallOff, H = 6.8;
const yawAt = i => Math.atan2(td.t[i][0], td.t[i][1]);
for (const run of runs) {
for (let j = 0; j < run.n; j++) {
const i = td.idx(run.i0 + j), i1 = td.idx(i + 1), y0 = td.h[i] - 0.3, y1 = td.h[i1] - 0.3;
const L0 = wo[0][i] + 0.5, L1 = wo[0][i1] + 0.5, Q0 = wo[1][i] + 0.5, Q1 = wo[1][i1] + 0.5;
const A = td.pointAt(i, L0), B = td.pointAt(i1, L1), C = td.pointAt(i, -Q0), D = td.pointAt(i1, -Q1);
tb.quad([A[0], y0, A[1]], [B[0], y1, B[1]], [B[0], y1 + H, B[1]], [A[0], y0 + H, A[1]], [206, 202, 194]);
tb.quad([D[0], y1, D[1]], [C[0], y0, C[1]], [C[0], y0 + H, C[1]], [D[0], y1 + H, D[1]], [206, 202, 194]);
tb.quad([A[0], y0 + H, A[1]], [B[0], y1 + H, B[1]], [D[0], y1 + H, D[1]], [C[0], y0 + H, C[1]], [70, 70, 74]);
tb.quad([C[0], y0 + H + 1.4, C[1]], [D[0], y1 + H + 1.4, D[1]], [B[0], y1 + H + 1.4, B[1]], [A[0], y0 + H + 1.4, A[1]], [128, 124, 118]);
tb.quad([A[0], y0 + 1.2, A[1]], [B[0], y1 + 1.2, B[1]], [B[0], y1 + 1.5, B[1]], [A[0], y0 + 1.5, A[1]], [60, 64, 70]);
tb.quad([D[0], y1 + 1.2, D[1]], [C[0], y0 + 1.2, C[1]], [C[0], y0 + 1.5, C[1]], [D[0], y1 + 1.5, D[1]], [60, 64, 70]);
if (j % 3 === 0) for (const lo of [-2.6, 0, 2.6]) { const p = td.pointAt(i, lo); gl.box(p[0], y0 + H - 0.08, p[1], 0.4, 0.08, 1.6, [255, 236, 200], yawAt(i)); }
if (j % 5 === 0) for (const [o, s] of [[L0 - 0.15, 1], [-Q0 + 0.15, -1]]) { const p = td.pointAt(i, o); gl.box(p[0], y0 + 3.6, p[1], 0.06, 0.18, 0.8, [255, 210, 150], yawAt(i)); }
}
// portals: a concrete face over each end
for (const e of [run.i0, td.idx(run.i0 + run.n)]) { const A = td.pointAt(e, wo[0][e] + 2.5), C = td.pointAt(e, -(wo[1][e] + 2.5)), y = td.h[e] - 0.3; tb.quad([A[0], y + H, A[1]], [C[0], y + H, C[1]], [C[0], y + H + 3.2, C[1]], [A[0], y + H + 3.2, A[1]], [214, 210, 200]); tb.quad([C[0], y + H, C[1]], [A[0], y + H, A[1]], [A[0], y + H + 3.2, A[1]], [C[0], y + H + 3.2, C[1]], [214, 210, 200]); }
addOccluder(td, (() => { const P = []; for (let j = 0; j <= run.n; j += 4) { const i = td.idx(run.i0 + j); P.push(td.pointAt(i, wo[0][i] + 1)); } for (let j = run.n; j >= 0; j -= 4) { const i = td.idx(run.i0 + j); P.push(td.pointAt(i, -(wo[1][i] + 1))); } return P; })(), td.h[run.i0] + H - 0.5, td.h[run.i0] + H + 1.5);
}
// road bridges that cross over the circuit
const R = tunBri(td); let nb = 0; const sc = td._sc || 1, grid = new SpatialGrid(25); for (let i = 0; i < td.N; i++) grid.add(td.c[i][0], td.c[i][1], i);
const WD = { motorway: 22, trunk: 18, primary: 14, secondary: 12, tertiary: 10, minor: 8, service: 6, path: 4, rail: 9, transit: 8 }; const done = [];
if (R && R.b) for (const Bq of R.b) { if (Bq.c === 'raceway') continue; const P = []; for (let k = 0; k < Bq.p.length; k += 2) P.push([Bq.p[k] * sc, Bq.p[k + 1] * sc]);
for (let k = 0; k < P.length - 1; k++) { const a = P[k], b = P[k + 1], L = Math.hypot(b[0] - a[0], b[1] - a[1]); if (L < 0.5) continue; const ux = (b[0] - a[0]) / L, uz = (b[1] - a[1]) / L;
let hitJ = -1, best = 1e9; for (let s = 0; s <= Math.ceil(L / 2); s++) { const x = a[0] + ux * Math.min(L, s * 2), z = a[1] + uz * Math.min(L, s * 2); for (const j of grid.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < best) { best = d; hitJ = j; } } }
if (hitJ < 0 || best > 16) continue; const t = td.t[hitJ]; if (Math.abs(t[0] * ux + t[1] * uz) > 0.7) continue; if (done.some(q => Math.min(td.fwd(q, hitJ), td.fwd(hitJ, q)) * td.ds < 30)) continue; done.push(hitJ);
if (td.tunnelRuns.some(r => td.fwd(r.i0, hitJ) <= r.n)) continue;
const c = td.c[hitJ], span = Math.max(wo[0][hitJ], wo[1][hitJ]) + 9, w = WD[Bq.c] || 9, y = td.h[hitJ] + 6.6, n = [-uz, ux];
const Pp = (s, o) => [c[0] + ux * s + n[0] * o, c[1] + uz * s + n[1] * o];
const a0 = Pp(-span, -w / 2), a1 = Pp(span, -w / 2), b0 = Pp(-span, w / 2), b1 = Pp(span, w / 2);
br.quad([a0[0], y, a0[1]], [a1[0], y, a1[1]], [b1[0], y, b1[1]], [b0[0], y, b0[1]], [150, 150, 152]); br.quad([b0[0], y - 1.3, b0[1]], [b1[0], y - 1.3, b1[1]], [a1[0], y - 1.3, a1[1]], [a0[0], y - 1.3, a0[1]], [120, 120, 124]);
br.quad([a0[0], y - 1.3, a0[1]], [a1[0], y - 1.3, a1[1]], [a1[0], y + 1.1, a1[1]], [a0[0], y + 1.1, a0[1]], [196, 196, 198]); br.quad([b1[0], y - 1.3, b1[1]], [b0[0], y - 1.3, b0[1]], [b0[0], y + 1.1, b0[1]], [b1[0], y + 1.1, b1[1]], [196, 196, 198]);
for (const s of [-span + 1.5, span - 1.5]) for (const o of [-w / 2 + 1, w / 2 - 1]) { const q = Pp(s, o); const gy = hfSample(HF_BUILD, q[0], q[1]); br.box(q[0], (gy + y - 1.3) / 2, q[1], 1.2, y - 1.3 - gy, 1.2, [176, 176, 178]); }
nb++;
} }
if (tb.count) root.addChild(meshEntity(app, 'Real Tunnels', tb, makeMaterial({ gloss: 0.3 }), { castShadows: true }));
if (gl.count) { const m = makeMaterial({ emissive: new pc.Color(1, 0.92, 0.75), emissiveIntensity: 2.5 }); root.addChild(meshEntity(app, 'Tunnel Lights', gl, m)); }
if (br.count) root.addChild(meshEntity(app, 'Road Bridges', br, makeMaterial({ gloss: 0.25 }), { castShadows: true }));
return [runs.map(r => Math.round(r.n * td.ds)), nb];
}

// =====================================================================
//  GOOGLE PHOTOREALISTIC 3D TILES (streamed through Cesium ion): the real city around the circuit
//  Our own small 3D Tiles walker + GLB reader (no extra libraries). The circuit corridor is cut out
//  so our own road, kerbs and barriers stay in charge; everything else is the real scanned world.
// =====================================================================
const G3D = { token: '', asset: 2275207, ep: null, epT: 0, root: null, gen: 0 };
function g3dEcef(lat, lon, h) { const a = 6378137, e2 = 6.69437999014e-3, la = lat * Math.PI / 180, lo = lon * Math.PI / 180, N = a / Math.sqrt(1 - e2 * Math.sin(la) ** 2); return [(N + h) * Math.cos(la) * Math.cos(lo), (N + h) * Math.cos(la) * Math.sin(lo), (N * (1 - e2) + h) * Math.sin(la)]; }
function g3dObbDist(box, p) { let d2 = 0; for (let k = 0; k < 3; k++) { const ax = box[3 + k * 3], ay = box[4 + k * 3], az = box[5 + k * 3], L = Math.hypot(ax, ay, az) || 1e-9; const t = ((p[0] - box[0]) * ax + (p[1] - box[1]) * ay + (p[2] - box[2]) * az) / L; const ex = Math.max(0, Math.abs(t) - L); d2 += ex * ex; } return Math.sqrt(d2); }
async function g3dEndpoint() {
if (G3D.ep && Date.now() - G3D.epT < 45 * 60 * 1000) return G3D.ep;
const r = await fetch('https://api.cesium.com/v1/assets/' + G3D.asset + '/endpoint?access_token=' + G3D.token); if (!r.ok) throw new Error('ion ' + r.status);
const j = await r.json(); const u = new URL(j.options.url); G3D.ep = { key: u.searchParams.get('key'), url: j.options.url, attributions: j.attributions || [] }; G3D.epT = Date.now(); G3D.root = null; return G3D.ep;
}
function g3dParseGlb(buf) {
const dv = new DataView(buf); if (dv.getUint32(0, true) !== 0x46546C67) return null;
const jl = dv.getUint32(12, true), js = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 20, jl)));
let bin = null, off = 20 + jl; if (off + 8 <= buf.byteLength) { const bl = dv.getUint32(off, true); bin = new Uint8Array(buf, off + 8, bl); }
const view = (bvI) => { const bv = js.bufferViews[bvI]; return new Uint8Array(bin.buffer, bin.byteOffset + (bv.byteOffset || 0), bv.byteLength); };
const acc = (i) => { const a = js.accessors[i], bv = js.bufferViews[a.bufferView], n = { SCALAR: 1, VEC2: 2, VEC3: 3, VEC4: 4 }[a.type], base = bin.byteOffset + (bv.byteOffset || 0) + (a.byteOffset || 0);
const T = { 5121: Uint8Array, 5123: Uint16Array, 5125: Uint32Array, 5126: Float32Array, 5122: Int16Array, 5120: Int8Array }[a.componentType], es = T.BYTES_PER_ELEMENT, stride = bv.byteStride || es * n;
if (stride === es * n && base % es === 0) return { d: new T(bin.buffer, base, a.count * n), n, norm: a.normalized, ct: a.componentType };
const out = new T(a.count * n), src = new DataView(bin.buffer); for (let k = 0; k < a.count; k++) for (let c = 0; c < n; c++) { const o = base + k * stride + c * es; out[k * n + c] = es === 4 ? (T === Float32Array ? src.getFloat32(o, true) : src.getUint32(o, true)) : es === 2 ? src.getUint16(o, true) : src.getUint8(o); } return { d: out, n, norm: a.normalized, ct: a.componentType };
};
const parts = [];
const visit = (ni, M) => { const nd = js.nodes[ni]; let m = M; if (nd.matrix) m = g3dMul(M, nd.matrix); if (nd.mesh != null) for (const pr of js.meshes[nd.mesh].primitives) { const mat = js.materials && js.materials[pr.material]; const ti = mat && mat.pbrMetallicRoughness && mat.pbrMetallicRoughness.baseColorTexture ? mat.pbrMetallicRoughness.baseColorTexture.index : null; const img = ti != null ? js.images[js.textures[ti].source] : null;
parts.push({ m, pos: acc(pr.attributes.POSITION), uv: pr.attributes.TEXCOORD_0 != null ? acc(pr.attributes.TEXCOORD_0) : null, idx: pr.indices != null ? acc(pr.indices) : null, img: img ? new Blob([view(img.bufferView)], { type: img.mimeType || 'image/jpeg' }) : null }); }
for (const c of nd.children || []) visit(c, m); };
const I = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]; for (const ni of (js.scenes ? js.scenes[js.scene || 0].nodes : [0])) visit(ni, I);
return { parts, copyright: js.asset && js.asset.copyright };
}
function g3dMul(a, b) { const o = new Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) { let s = 0; for (let k = 0; k < 4; k++) s += a[k * 4 + r] * b[c * 4 + k]; o[c * 4 + r] = s; } return o; }

async function loadGoogle3D(app, td, root, opts) {
const OD = osmData(td); if (!OD) return; const gen = ++G3D.gen; const alive = () => gen === G3D.gen && window.f1 && window.f1.td === td && root.parent;
const status = (s) => { td.g3d = s; };
status('connecting');
let ep; try { ep = await g3dEndpoint(); } catch (e) { status('off: ' + e.message); return; }
const base = 'https://tile.googleapis.com'; let session = null;
const getJ = async (uri) => { const u = new URL(uri, base + '/v1/3dtiles/'); u.searchParams.set('key', ep.key); if (session && !u.searchParams.get('session')) u.searchParams.set('session', session); const r = await fetch(u); if (!r.ok) throw new Error('tiles ' + r.status); return r.json(); };
if (!G3D.root) G3D.root = await (await fetch(ep.url)).json();
const sc = td._sc || 1, lat0 = OD.lat0, lon0 = OD.lon0, kx = Math.cos(lat0 * Math.PI / 180) * 111320;
// sample points along the circuit (ECEF) for distance-based detail
const samp = []; const step = Math.max(1, Math.round(90 / td.ds)); for (let i = 0; i < td.N; i += step) { const c = td.c[i]; samp.push(g3dEcef(lat0 - c[1] / sc / 110540, lon0 + c[0] / sc / kx, (OD.e0 || 0) + td.h[i] + 45)); }
const near = (box) => { let b = 1e12; for (const p of samp) { const d = g3dObbDist(box, p); if (d < b) b = d; } return b; };
const R = opts.radius || 1300, list = [];
const walk = async (tile) => { if (!alive()) return; const box = tile.boundingVolume && tile.boundingVolume.box; if (!box) return; const d = near(box); if (d > R) return;
const want = td.def.id === 'monaco' && d < 70 ? 0.7 : d < 130 ? 2.1 : d < 380 ? 4.1 : d < 800 ? 12.1 : 32.2; /* sharp right next to the circuit, coarser further away */ const c = tile.content;
if (c && c.uri && /\.json/.test(c.uri)) { if (!session) { const s = new URL(c.uri, base).searchParams.get('session'); if (s) session = s; } const sub = await getJ(c.uri); await walk(sub.root); return; }
if (tile.geometricError <= want || !tile.children || !tile.children.length) { if (c && c.uri) list.push({ uri: c.uri, d }); return; }
await Promise.all(tile.children.map(walk)); };
status('finding tiles'); let walking = true;
const walkP = walk(G3D.root.root).catch(e => { status('off: ' + e.message); }).then(() => { walking = false; }); // tiles start loading while the rest are still being found
// ECEF -> game coordinates
const O = g3dEcef(lat0, lon0, 0), sl = Math.sin(lat0 * Math.PI / 180), cl = Math.cos(lat0 * Math.PI / 180), so = Math.sin(lon0 * Math.PI / 180), co = Math.cos(lon0 * Math.PI / 180);
const grid = new SpatialGrid(25); for (let i = 0; i < td.N; i++) grid.add(td.c[i][0], td.c[i][1], i);
const corridor = (x, z) => { let bi = -1, bd = 1e9; for (const j of grid.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < bd) { bd = d; bi = j; } } if (bi < 0) return false; const c = td.c[bi], n = td.n[bi], lat = (x - c[0]) * n[0] + (z - c[1]) * n[1], s = lat > 0 ? 0 : 1, al = Math.abs(lat);
if (al < td.wallOff[s][bi] + 2.2) return td.h[bi]; if (td.pitLat && !isNaN(td.pitLat[bi]) && Math.sign(lat) === Math.sign(td.pitLat[bi]) && al < Math.abs(td.pitLat[bi]) + 8) return td.h[bi]; return false; };
const SP = (td.realStandPolys || []).map(P => { let a = 1e9, b = -1e9, c = 1e9, d = -1e9; for (const p of P) { a = Math.min(a, p[0]); b = Math.max(b, p[0]); c = Math.min(c, p[1]); d = Math.max(d, p[1]); } return { P, a, b, c, d }; });
const inStand = (x, z) => { for (const s of SP) if (x > s.a && x < s.b && z > s.c && z < s.d && pointInPoly(x, z, s.P)) return true; return false; }; // our grandstands (with crowds) stand on the real footprints
let yOff = null; const pend = []; let done = 0, tris = 0, copyright = new Set();
const group = new pc.Entity('Google 3D'); root.addChild(group); td.g3dGroup = group;
const night = opts.night ? 0.32 : 1;
const build = (tp) => {
const { pos, uv, idx, m } = tp.part, n = pos.d.length / 3, P = new Float32Array(n * 3), U = uv ? new Float32Array(n * 2) : null, cut = new Uint8Array(n);
for (let k = 0; k < n; k++) { const x = pos.d[k * 3], y = pos.d[k * 3 + 1], z = pos.d[k * 3 + 2];
const wx = m[0] * x + m[4] * y + m[8] * z + m[12], wy = m[1] * x + m[5] * y + m[9] * z + m[13], wz = m[2] * x + m[6] * y + m[10] * z + m[14];
const X = wx - O[0], Y = -wz - O[1], Z = wy - O[2]; // glTF is y-up: 3D Tiles puts it back to z-up (ECEF)
const e = -so * X + co * Y, nn = -sl * co * X - sl * so * Y + cl * Z, u = cl * co * X + cl * so * Y + sl * Z;
P[k * 3] = e * sc; P[k * 3 + 1] = u; P[k * 3 + 2] = -nn * sc;
if (U) { let a = uv.d[k * 2], b = uv.d[k * 2 + 1]; if (uv.ct === 5123 && uv.norm) { a /= 65535; b /= 65535; } U[k * 2] = a; U[k * 2 + 1] = b; } }
return { P, U, n };
};
const alignFrom = (P, n) => { // the road surface right at the circuit: match the scanned ground to our track height once
const dif = []; for (let k = 0; k < n; k += 1) { const x = P[k * 3], z = P[k * 3 + 2]; let bi = -1, bd = 36; for (const j of grid.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < bd) { bd = d; bi = j; } } if (bi >= 0) dif.push(td.h[bi] - P[k * 3 + 1]); }
return dif; };
let difs = [];
const finish = (g) => {
const { P, U, n } = g.geo, I = g.part.idx ? g.part.idx.d : null, triCount = I ? I.length / 3 : n / 3, keep = [];
for (let t = 0; t < triCount; t++) { const a = I ? I[t * 3] : t * 3, b = I ? I[t * 3 + 1] : t * 3 + 1, c = I ? I[t * 3 + 2] : t * 3 + 2; const cx = (P[a * 3] + P[b * 3] + P[c * 3]) / 3, cz = (P[a * 3 + 2] + P[b * 3 + 2] + P[c * 3 + 2]) / 3, cy = (P[a * 3 + 1] + P[b * 3 + 1] + P[c * 3 + 1]) / 3 + yOff; const hc = corridor(cx, cz); if (hc !== false && cy < hc + 7.5) continue; if (inStand(cx, cz)) continue; keep.push(a, c, b); }
if (!keep.length) return; for (let k = 0; k < n; k++) P[k * 3 + 1] += yOff;
const mesh = new pc.Mesh(app.graphicsDevice); mesh.setPositions(P); if (U) mesh.setUvs(0, U); mesh.setIndices(n > 65535 ? new Uint32Array(keep) : new Uint16Array(keep)); mesh.update(pc.PRIMITIVE_TRIANGLES);
const mat = new pc.StandardMaterial(); mat.useLighting = false; mat.useSkybox = false; mat.diffuse = new pc.Color(0, 0, 0); mat.emissive = new pc.Color(night, night, night); mat.cull = pc.CULLFACE_NONE; if (g.tex) mat.emissiveMap = g.tex; mat.update();
const e = new pc.Entity('g3d'); e.addComponent('render', { meshInstances: [new pc.MeshInstance(mesh, mat)], castShadows: false, receiveShadows: false }); group.addChild(e); tris += keep.length / 3;
};
const fetchOne = async (it) => {
const u = new URL(it.uri, base); u.searchParams.set('key', ep.key); if (session) u.searchParams.set('session', session);
const r = await fetch(u); if (!r.ok) return; const G = g3dParseGlb(await r.arrayBuffer()); if (!G) return; if (G.copyright) G.copyright.split(';').forEach(s => copyright.add(s.trim()));
for (const part of G.parts) { let tex = null; if (part.img) { try { const bm = await createImageBitmap(part.img); tex = new pc.Texture(app.graphicsDevice, { width: bm.width, height: bm.height, mipmaps: true, addressU: pc.ADDRESS_CLAMP_TO_EDGE, addressV: pc.ADDRESS_CLAMP_TO_EDGE, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR }); tex.setSource(bm); } catch (e) { } }
const geo = build({ part }); const g = { part, geo, tex };
if (yOff == null) { difs = difs.concat(alignFrom(geo.P, geo.n)); pend.push(g); if (difs.length > 400 || done > 25) { difs.sort((a, b) => a - b); yOff = difs.length ? difs[Math.floor(difs.length * 0.5)] : (td.h[td.startIdx] || 0); td.g3dOff = yOff; for (const q of pend.splice(0)) finish(q); } }
else finish(g); }
done++; status('loading ' + done + '/' + list.length);
};
let qi = 0; const worker = async () => { while (alive() && (walking || qi < list.length)) { if (qi >= list.length) { await new Promise(r => setTimeout(r, 60)); continue; } if (qi === 0 || qi % 20 === 0) { const rest = list.splice(qi); rest.sort((a, b) => a.d - b.d); list.push(...rest); } const it = list[qi++]; try { await fetchOne(it); } catch (e) { } } };
await Promise.all([worker(), worker(), worker(), worker(), worker(), worker(), walkP]); if (!list.length) { status('none here'); return; }
if (!alive()) { group.destroy(); return; }
if (yOff == null) { yOff = td.h[td.startIdx] || 0; for (const q of pend.splice(0)) finish(q); }
td.g3dCopyright = [...copyright].filter(Boolean).join(', ');
status('ready ' + list.length + ' tiles, ' + Math.round(tris / 1000) + 'k triangles');
if (opts.onReady) opts.onReady(td.g3dCopyright);
}
// once the real 3D city is in, hide our own stand-ins for the same things (buildings, trees, roads) inside its reach
function g3dSwap(root, td) {
const hide = /^(OSM Buildings|OSM Towers|OSM Halls|OSM Roofs|OSM Roof Details|Facade Details|Mullions|Shop Fronts|Street Props|OSM Trees|Forest Cards|Mapped Trees|Mapped Tree Cards|Real Roads|Road Lines|Car Parks|Car Park Lines|Sidewalks|Yachts|Landmark Dome|Landmark Tower|Mapped Towers|Stadiums|Stadium Crowd|Stadium Roofs|Road Bridges|Buildings|Town2|Palms|Trees|OSM Water|Boats|Real Skyline)$/;
root.forEach(e => { if (e.render && hide.test(e.name)) e.enabled = false; });
// drop our flat ground a little under the scanned ground everywhere except right next to the circuit, so the two never flicker
try { const sg = root.findByName('Satellite Ground'); if (sg && sg.render) { const mesh = sg.render.meshInstances[0].mesh; const P = []; mesh.getPositions(P); const grid = new SpatialGrid(40); for (let i = 0; i < td.N; i++) grid.add(td.c[i][0], td.c[i][1], i);
for (let k = 0; k < P.length; k += 3) { const x = P[k], z = P[k + 2]; let bi = -1, bd = 1e9; for (const j of grid.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < bd) { bd = d; bi = j; } }
let out = 60; if (bi >= 0) { const c = td.c[bi], n = td.n[bi], lat = (x - c[0]) * n[0] + (z - c[1]) * n[1], s = lat > 0 ? 0 : 1; out = Math.abs(lat) - td.wallOff[s][bi] - 2.5; if (td.pitLat && !isNaN(td.pitLat[bi]) && Math.sign(lat) === Math.sign(td.pitLat[bi])) out = Math.abs(lat) - Math.abs(td.pitLat[bi]) - 9; }
if (out > 0) P[k + 1] -= Math.min(5, 0.6 + out * 0.4); }
mesh.setPositions(P); mesh.update(); } } catch (e) { console.warn('g3d ground', e); }
const sea = root.findByName('Sea'); if (sea) sea.translate(0, -1.5, 0);
}

// =====================================================================
//  REALISTIC CITY LOOK (Monaco): lights the scanned 3D city with a real sun and shadows, a computed
//  sky, reflective water, yachts, scanned asphalt and car paint. Press F for a flight around the city.
// =====================================================================
const CITY = {
sky(app,sun,W=1024,H=512,opt={}){
  const Re=6371e3,Ra=6471e3,bR=[5.8e-6,13.5e-6,33.1e-6],bM=opt.mie||9e-6,HR=8000,HM=1200,g=.78,N=14,NL=5,I=opt.I||20;
  const ray=(oy,dy)=>{const b=oy*dy,c=oy*oy-Ra*Ra;return -b+Math.sqrt(Math.max(0,b*b-c));};
  const P=new Int32Array(512);{let s=opt.seed||7;const r=()=>(s=(s*16807)%2147483647)/2147483647;for(let i=0;i<256;i++)P[i]=i;for(let i=255;i>0;i--){const j=Math.floor(r()*(i+1));[P[i],P[j]]=[P[j],P[i]];}for(let i=0;i<256;i++)P[i+256]=P[i];}
  const vn=(x,y)=>{const X=Math.floor(x),Y=Math.floor(y);let u=x-X,v=y-Y;u=u*u*(3-2*u);v=v*v*(3-2*v);const h=(a,b)=>P[P[a&255]+(b&255)]/255;return (h(X,Y)*(1-u)+h(X+1,Y)*u)*(1-v)+(h(X,Y+1)*(1-u)+h(X+1,Y+1)*u)*v;};
  const fbm=(x,y,o)=>{let a=.5,s=0;for(let i=0;i<o;i++){s+=a*vn(x,y);x=x*2.03+17.1;y=y*2.03+9.2;a*=.5;}return s;};
  const scat=(d)=>{const L=ray(Re+30,d[1]),ds=L/N,mu=d[0]*sun[0]+d[1]*sun[1]+d[2]*sun[2];const pR=3/(16*Math.PI)*(1+mu*mu),pM=3/(8*Math.PI)*((1-g*g)*(1+mu*mu))/((2+g*g)*Math.pow(1+g*g-2*g*mu,1.5));
   let oR=0,oM=0;const R=[0,0,0],M=[0,0,0];
   for(let i=0;i<N;i++){const t=(i+.5)*ds,x=d[0]*t,y=Re+30+d[1]*t,z=d[2]*t,r=Math.hypot(x,y,z),h=Math.max(0,r-Re),hr=Math.exp(-h/HR)*ds,hm=Math.exp(-h/HM)*ds;oR+=hr;oM+=hm;
    const cz=(x*sun[0]+y*sun[1]+z*sun[2])/r;const LL=ray(r,cz)/NL;let lR=0,lM=0;for(let k=0;k<NL;k++){const tt=(k+.5)*LL,hh=Math.max(0,Math.hypot(x+sun[0]*tt,y+sun[1]*tt,z+sun[2]*tt)-Re);lR+=Math.exp(-hh/HR)*LL;lM+=Math.exp(-hh/HM)*LL;}
    for(let c=0;c<3;c++){const ta=bR[c]*(oR+lR)+bM*1.1*(oM+lM),a=Math.exp(-ta)+.42*Math.exp(-.3*ta);R[c]+=a*hr;M[c]+=a*hm;}}
   return [0,1,2].map(c=>I*(R[c]*bR[c]*pR+M[c]*bM*pM));};
  // low-res scattering grid, then full-res clouds on top
  const gw=128,gh=65,G=new Float32Array(gw*gh*3);for(let j=0;j<gh;j++){const el=Math.pow(j/(gh-1),2)*Math.PI/2+.004;for(let i=0;i<gw;i++){const az=(i/gw)*2*Math.PI;const s=scat([Math.cos(el)*Math.sin(az),Math.sin(el),Math.cos(el)*Math.cos(az)]);G.set(s,(j*gw+i)*3);}}
  const look=(az,el,o)=>{const a=((az/(2*Math.PI))%1+1)%1*gw,b=Math.sqrt(Math.max(0,el)/(Math.PI/2))*(gh-1);const i=Math.floor(a),j=Math.min(gh-2,Math.floor(b)),u=a-i,v=Math.min(1,b-j);for(let c=0;c<3;c++){const q=(x,y)=>G[(y*gw+((x%gw)+gw)%gw)*3+c];o[c]=(q(i,j)*(1-u)+q(i+1,j)*u)*(1-v)+(q(i,j+1)*(1-u)+q(i+1,j+1)*u)*v;}return o;};
  const T=Math.exp(-1/Math.max(.05,sun[1])*.12),sc=[1.0*T+.05,(.86-.25*(1-sun[1]))*T+.05,(.72-.42*(1-sun[1]))*T+.05];
  const D=new Float32Array(W*H*4),o=[0,0,0];const cov=opt.cover==null?.47:opt.cover;
  this.horizon=look(Math.atan2(sun[0],sun[2])+1.6,.03,[0,0,0]);
  for(let y=0;y<H;y++){const el=(.5-(y+.5)/H)*Math.PI;for(let x=0;x<W;x++){
   // PlayCanvas equirect: direction from uv
   const az=((x+.5)/W)*2*Math.PI-Math.PI;const ce=Math.cos(el),d=[Math.sin(az)*ce,Math.sin(el),Math.cos(az)*ce];look(az,Math.max(el,.004),o);
   if(el<0){const l=(o[0]+o[1]+o[2])/3*.42;o[0]=l*.98;o[1]=l;o[2]=l*1.08;}
   else{const mu=d[0]*sun[0]+d[1]*sun[1]+d[2]*sun[2];
    if(el>.015){const s=1/(d[1]+.06),px=d[0]*s*1.5+31,pz=d[2]*s*1.5+57;let w=fbm(px,pz,6);let den=Math.min(1,Math.max(0,(w-cov)*5.5));
     if(den>0){const w2=fbm(px+sun[0]*.16,pz+sun[2]*.16,5);const lit=Math.min(1,Math.max(0,.62+(w-w2)*4.2-den*.22));const ed=Math.pow(Math.max(0,mu),10)*(1-den)*2.2;const f=den*Math.min(1,(el-.015)*7)*.93;
      for(let c=0;c<3;c++){const amb=o[c]*.75+.05,cl=amb+sc[c]*(lit*1.15+ed);o[c]=o[c]*(1-f)+cl*f;}}
     const ci=fbm(px*.5+90,pz*2.2+10,5);const cf=Math.min(.28,Math.max(0,(ci-.5)*1.1))*Math.min(1,el*5);for(let c=0;c<3;c++)o[c]=o[c]*(1-cf)+sc[c]*1.0*cf;}
    if(mu>.9996){const k=(mu-.9996)/.0004;for(let c=0;c<3;c++)o[c]+=sc[c]*Math.min(1,k*3)*40;}}
   const q=(y*W+x)*4;D[q]=o[0];D[q+1]=o[1];D[q+2]=o[2];D[q+3]=1;}}
  const tex=new pc.Texture(app.graphicsDevice,{width:W,height:H,format:pc.PIXELFORMAT_RGBA32F,mipmaps:false,projection:pc.TEXTUREPROJECTION_EQUIRECT,addressU:pc.ADDRESS_REPEAT,addressV:pc.ADDRESS_CLAMP_TO_EDGE,minFilter:pc.FILTER_LINEAR,magFilter:pc.FILTER_LINEAR,levels:[D]});
  this.skyTex=tex;const cube=pc.EnvLighting.generateSkyboxCubemap(tex,1024),src=pc.EnvLighting.generateLightingSource(tex),atlas=pc.EnvLighting.generateAtlas(src);
  this.cube=cube;app.scene.envAtlas=atlas;app.scene.skybox=cube;app.scene.skyboxMip=0;app.scene.skyboxIntensity=opt.sky||1;app.scene.exposure=opt.exp||1;return this;
 },
relight(game, o = {}) {
  const app = game.app, dev = app.graphicsDevice, grp = game.td.g3dGroup, L = grp.children.slice(); let cut = 0;
  const T = L.map(e => { const mi = e.render.meshInstances[0], P = [], I = [], U = []; mi.mesh.getPositions(P); mi.mesh.getIndices(I); mi.mesh.getUvs(0, U); return { P, I, U, tex: mi.material.emissiveMap }; }).filter(t => t.tex && t.U.length);
  // sea level = the most common height below the lowest bit of track
  const h = new Map(), lo = Math.min(...game.td.h); for (const t of T) for (let i = 1; i < t.P.length; i += 3) { const k = Math.round(t.P[i] * 10); h.set(k, (h.get(k) || 0) + 1); }
  let b = 0; for (const k of h.keys()) { if (k / 10 >= lo - 2) continue; let v = 0; for (let j = -3; j <= 3; j++) v += h.get(k + j) || 0; if (v > b) { b = v; this.seaY = k / 10; } } const sy = this.seaY;
  let layer = app.scene.layers.getLayerByName('CityReflect'); if (!layer) { layer = new pc.Layer({ name: 'CityReflect' }); app.scene.layers.push(layer); } this.layer = layer;
  // 1. throw away the scanned sea surface (blue, flat, at sea level): real water replaces it
  const pcv = document.createElement('canvas'), pg = pcv.getContext('2d', { willReadFrequently: true });
  for (const t of T) { const { P, U, I } = t, src = t.tex.getSource(), W = src.width, H = src.height; t.K = []; t.low = false; for (let i = 1; i < P.length; i += 3) if (P[i] < sy + 3) { t.low = true; break; }
    let px = null; if (t.low) { pcv.width = W; pcv.height = H; pg.drawImage(src, 0, 0); px = pg.getImageData(0, 0, W, H).data; }
    for (let q = 0; q < I.length; q += 3) { const A = I[q], B = I[q + 2], C = I[q + 1], ya = P[A * 3 + 1], yb = P[B * 3 + 1], yc = P[C * 3 + 1], mx = Math.max(ya, yb, yc), mn = Math.min(ya, yb, yc);
      if (t.low) { if (mx < sy + 0.4) { cut++; continue; } if (mx < sy + 4 && mx - mn < 1.5) { const u = (U[A * 2] + U[B * 2] + U[C * 2]) / 3, v = (U[A * 2 + 1] + U[B * 2 + 1] + U[C * 2 + 1]) / 3, k = (Math.min(H - 1, Math.max(0, Math.floor(v * H))) * W + Math.min(W - 1, Math.max(0, Math.floor(u * W)))) * 4; if (px[k + 2] > px[k] * 1.22 && px[k] < 120) { cut++; continue; } } }
      if (this.dropTri(P, U, A, B, C, () => { if (!px) { pcv.width = W; pcv.height = H; pg.drawImage(src, 0, 0); px = pg.getImageData(0, 0, W, H).data; } return px; }, W, H, sy, game.td)) { cut++; continue; }
      t.K.push(A, B, C); } }
  // 2. find boats floating on their own and swap them for clean models
  const G = 1400, gx = -700, gz = -700, hg = new Float32Array(G * G).fill(-1e9), cell = (x, z) => { const i = Math.floor(x - gx), j = Math.floor(z - gz); return i < 0 || j < 0 || i >= G || j >= G ? -1 : j * G + i; };
  const mark = (ax, ay, az, bx, by, bz, cx, cy, cz, d) => { const c = cell((ax + bx + cx) / 3, (az + bz + cz) / 3); const y = Math.max(ay, by, cy); if (c >= 0 && y > hg[c]) hg[c] = y; const s = Math.max(Math.abs(ax - bx), Math.abs(az - bz), Math.abs(bx - cx), Math.abs(bz - cz), Math.abs(ax - cx), Math.abs(az - cz)); if (s < 0.9 || d > 7) return; const X = (ax + bx) / 2, Y = (ay + by) / 2, Z = (az + bz) / 2, x = (bx + cx) / 2, yy = (by + cy) / 2, z = (bz + cz) / 2, u = (ax + cx) / 2, v = (ay + cy) / 2, w = (az + cz) / 2; mark(ax, ay, az, X, Y, Z, u, v, w, d + 1); mark(X, Y, Z, bx, by, bz, x, yy, z, d + 1); mark(u, v, w, x, yy, z, cx, cy, cz, d + 1); mark(X, Y, Z, x, yy, z, u, v, w, d + 1); };
  for (const t of T) if (t.low) { const P = t.P; for (let q = 0; q < t.K.length; q += 3) { const a = t.K[q] * 3, b2 = t.K[q + 1] * 3, c = t.K[q + 2] * 3; if (Math.max(P[a + 1], P[b2 + 1], P[c + 1]) < sy + 0.9) continue; mark(P[a], P[a + 1], P[a + 2], P[b2], P[b2 + 1], P[b2 + 2], P[c], P[c + 1], P[c + 2], 0); } }
  for (const t of T) if (!t.low) for (let i = 0; i < t.P.length; i += 3) { const c = cell(t.P[i], t.P[i + 2]); if (c >= 0) hg[c] = Math.max(hg[c], t.P[i + 1]); }
  const lab = new Int32Array(G * G), boats = []; let id = 0; const st = [];
  for (let s = 0; s < G * G; s++) { if (lab[s] || hg[s] < sy + 0.9) continue; id++; st.push(s); lab[s] = id; const C = []; let top = -1e9; while (st.length) { const c = st.pop(); if (C.length < 4000) C.push(c); else C.big = 1; top = Math.max(top, hg[c]); const x = c % G, y = (c - x) / G; for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= G || Y >= G) continue; const k = Y * G + X; if (!lab[k] && hg[k] > sy + 0.9) { lab[k] = id; st.push(k); } } }
    if (C.big || C.length < 14) continue; let mx = 0, mz = 0; for (const c of C) { mx += c % G; mz += Math.floor(c / G); } mx /= C.length; mz /= C.length; let xx = 0, zz = 0, xz = 0; for (const c of C) { const x = c % G - mx, z = Math.floor(c / G) - mz; xx += x * x; zz += z * z; xz += x * z; } const an = 0.5 * Math.atan2(2 * xz, xx - zz), ca = Math.cos(an), sa = Math.sin(an); let a0 = 1e9, a1 = -1e9, b0 = 1e9, b1 = -1e9; for (const c of C) { const x = c % G - mx, z = Math.floor(c / G) - mz, p = x * ca + z * sa, q = -x * sa + z * ca; a0 = Math.min(a0, p); a1 = Math.max(a1, p); b0 = Math.min(b0, q); b1 = Math.max(b1, q); }
    const len = a1 - a0 + 1, wid = b1 - b0 + 1, ht = top - sy; if (len < 7 || len > 95 || len / wid < 1.7 || len / wid > 7.5 || ht < 1.6 || ht > len * 0.75) continue; const ox = mx + (a0 + a1) / 2 * ca - (b0 + b1) / 2 * sa, oz = mz + (a0 + a1) / 2 * sa + (b0 + b1) / 2 * ca; boats.push({ id, x: ox + gx, z: oz + gz, len, wid, yaw: Math.atan2(ca, sa) }); }
  const gone = new Set(boats.map(q => q.id)); this.boats = boats;
  if (gone.size) for (const t of T) if (t.low) { const P = t.P, K = []; for (let q = 0; q < t.K.length; q += 3) { const a = t.K[q] * 3, b2 = t.K[q + 1] * 3, c = t.K[q + 2] * 3; const x = (P[a] + P[b2] + P[c]) / 3, z = (P[a + 2] + P[b2 + 2] + P[c + 2]) / 3; let hit = false; for (const [dx, dz] of [[0, 0], [1.5, 0], [-1.5, 0], [0, 1.5], [0, -1.5]]) { const k = cell(x + dx, z + dz); if (k >= 0 && gone.has(lab[k])) { hit = true; break; } } if (!hit) K.push(t.K[q], t.K[q + 1], t.K[q + 2]); } t.K = K; }
  // 3. merge thousands of tiles into a few big batches. Neighbours share a batch, so chunks of city can be skipped off screen
  const mort = (x, z) => { let r = 0; for (let i = 0; i < 10; i++) r |= ((x >> i & 1) << (2 * i)) | ((z >> i & 1) << (2 * i + 1)); return r; };
  for (const t of T) { let x = 0, z = 0; for (let i = 0; i < t.P.length; i += 3) { x += t.P[i]; z += t.P[i + 2]; } const n = t.P.length / 3; t.k = mort(Math.max(0, Math.min(1023, Math.floor((x / n + 4096) / 8))), Math.max(0, Math.min(1023, Math.floor((z / n + 4096) / 8)))); }
  T.sort((a, c) => a.k - c.k);
  const S = 4096; let free, cur = null; const batches = []; const open = () => { const cv = document.createElement('canvas'); cv.width = cv.height = S; cur = { cv, g: cv.getContext('2d'), P: [], N: [], U: [], I: [], R: [], n: 0 }; free = [[0, 0, S]]; batches.push(cur); };
  const alloc = (s) => { let bi = -1; for (let i = 0; i < free.length; i++) if (free[i][2] >= s && (bi < 0 || free[i][2] < free[bi][2])) bi = i; if (bi < 0) return null; let [x, y, w] = free.splice(bi, 1)[0]; while (w > s) { w /= 2; free.push([x + w, y, w], [x, y + w, w], [x + w, y + w, w]); } return [x, y]; };
  open();
  // scanned walls are crumpled: average the shading of nearby points that face the same way so they read as flat
  const acc = [new Map(), new Map()], dirs = (x, y, z) => { if (y > 0.75) return 0; if (y < -0.75) return 1; return 2 + ((Math.round(Math.atan2(x, z) / (Math.PI / 4)) + 8) % 8); }, key = (P, i, n, g) => { const o = g * 2.5; return ((Math.floor((P[i] + o) / 5) + 1000) * 2000 + Math.floor((P[i + 2] + o) / 5) + 1000) * 2000 + (Math.floor((P[i + 1] + o) / 5) + 100) * 10 + n; };
  for (const t of T) { if (!t.K.length) continue; const P = t.P, N = t.N = pc.calculateNormals(P, t.K); for (let i = 0; i < P.length; i += 3) { const n = dirs(N[i], N[i + 1], N[i + 2]); for (let g = 0; g < 2; g++) { const k = key(P, i, n, g); let q = acc[g].get(k); if (!q) acc[g].set(k, q = [0, 0, 0]); q[0] += N[i]; q[1] += N[i + 1]; q[2] += N[i + 2]; } } }
  for (const t of T) { if (!t.K.length) continue; const { P, N } = t; for (let i = 0; i < P.length; i += 3) { let x = N[i] * 0.3, y = N[i + 1] * 0.3, z = N[i + 2] * 0.3; const n = dirs(N[i], N[i + 1], N[i + 2]); for (let g = 0; g < 2; g++) { const q = acc[g].get(key(P, i, n, g)), l = Math.hypot(q[0], q[1], q[2]) || 1; x += q[0] / l * 0.5; y += q[1] / l * 0.5; z += q[2] / l * 0.5; } const l = Math.hypot(x, y, z) || 1; N[i] = x / l; N[i + 1] = y / l; N[i + 2] = z / l; } }
  for (const t of T) { if (!t.K.length) continue; const { P, U, K } = t, src = t.tex.getSource(), W = src.width, H = src.height, s = Math.min(S, 2 ** Math.ceil(Math.log2(Math.max(W, H)))); let a = alloc(s); if (!a) { open(); a = alloc(s); } cur.g.drawImage(src, a[0], a[1], W, H);
    const N = t.N, n0 = cur.n; for (let i = 0; i < P.length; i++) { cur.P.push(P[i]); cur.N.push(N[i]); }
    for (let i = 0; i < U.length; i += 2) cur.U.push((a[0] + 0.75 + Math.min(1, Math.max(0, U[i])) * (W - 1.5)) / S, (a[1] + 0.75 + Math.min(1, Math.max(0, U[i + 1])) * (H - 1.5)) / S);
    for (let q = 0; q < K.length; q += 3) { cur.I.push(K[q] + n0, K[q + 1] + n0, K[q + 2] + n0); if (Math.max(P[K[q] * 3 + 1], P[K[q + 1] * 3 + 1], P[K[q + 2] * 3 + 1]) > sy + 1.4) cur.R.push(K[q] + n0, K[q + 1] + n0, K[q + 2] + n0); } cur.n += P.length / 3; }
  for (const e of L) { const m = e.render.meshInstances[0].material; if (m.emissiveMap) m.emissiveMap.destroy(); e.destroy(); m.destroy(); }
  for (const q of batches) { if (!q.n) continue; const tex = new pc.Texture(dev, { width: S, height: S, format: pc.PIXELFORMAT_RGBA8, mipmaps: true, anisotropy: 8, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR, addressU: pc.ADDRESS_CLAMP_TO_EDGE, addressV: pc.ADDRESS_CLAMP_TO_EDGE }); tex.setSource(q.cv); tex.upload();
    const m = new pc.StandardMaterial(); m.diffuse = new pc.Color(1, 1, 1).mulScalar(o.dif || 0.8); m.diffuseMap = tex; m.gloss = 0.3; m.useMetalness = true; m.metalness = 0; m.twoSidedLighting = true; m.cull = pc.CULLFACE_NONE; m.update();
    const mk = (I) => { const M = new pc.Mesh(dev); M.setPositions(q.P); M.setNormals(q.N); M.setUvs(0, q.U); M.setIndices(new Uint32Array(I)); M.update(pc.PRIMITIVE_TRIANGLES); return new pc.MeshInstance(M, m); };
    const e = new pc.Entity('g3d'); e.addComponent('render', { meshInstances: [mk(q.I)], castShadows: true, receiveShadows: true, layers: [pc.LAYERID_WORLD] }); grp.addChild(e);
    if (q.R.length) { const r = new pc.Entity('g3dRefl'); r.addComponent('render', { meshInstances: [mk(q.R)], castShadows: false, layers: [layer.id] }); grp.addChild(r); } }
  return T.length + ' tiles -> ' + batches.length + ' batches, ' + boats.length + ' boats';
},
sun(game,dir,I,col,dist){const l=game.app.root.findByName('Light'),L=l.light;const q=new pc.Quat().setFromDirections(new pc.Vec3(0,1,0),new pc.Vec3(...dir));l.setRotation(q);L.intensity=I;L.color=new pc.Color(...col);L.shadowDistance=dist;L.numCascades=4;L.cascadeDistribution=.72;L.shadowResolution=4096;L.shadowBias=.25;L.normalOffsetBias=.35;L.shadowIntensity=1;L.castShadows=true;},
dir: (elD,azD)=>{const e=elD*Math.PI/180,a=azD*Math.PI/180;return [Math.cos(e)*Math.sin(a),Math.sin(e),Math.cos(e)*Math.cos(a)];},
water(game){
  const app=game.app,dev=app.graphicsDevice,root=game.scene.root;for(const nm of ['Sea','Beach','OSM Water','Boats'])for(const e of root.find(x=>x.name===nm))e.enabled=false;
  // mirrored camera: the city really reflects in the harbour
  const rt=new pc.RenderTarget({colorBuffer:new pc.Texture(dev,{width:1024,height:576,format:pc.PIXELFORMAT_RGBA16F,mipmaps:false,minFilter:pc.FILTER_LINEAR,magFilter:pc.FILTER_LINEAR,addressU:pc.ADDRESS_CLAMP_TO_EDGE,addressV:pc.ADDRESS_CLAMP_TO_EDGE}),depth:true});
  const rc=new pc.Entity('ReflectCam');rc.addComponent('camera',{layers:[this.layer.id,pc.LAYERID_SKYBOX],priority:-5,renderTarget:rt,nearClip:1,farClip:12000,clearColor:new pc.Color(.5,.6,.7),toneMapping:pc.TONEMAP_LINEAR,gammaCorrection:pc.GAMMA_NONE});app.root.addChild(rc);this.rc=rc;
  const mesh=pc.Mesh.fromGeometry(dev,new pc.PlaneGeometry({halfExtents:new pc.Vec2(20000,20000),widthSegments:40,lengthSegments:40}));
  const mat=new pc.ShaderMaterial({uniqueName:'CityWater',attributes:{aPosition:pc.SEMANTIC_POSITION},
   vertexGLSL:`attribute vec3 aPosition;uniform mat4 matrix_model;varying vec3 vW;varying vec4 vC;void main(){vec4 w=matrix_model*vec4(aPosition,1.);vW=w.xyz;vC=matrix_viewProjection*w;gl_Position=vC;}`,
   fragmentGLSL:`precision highp float;varying vec3 vW;varying vec4 vC;uniform vec3 uSun,uSunCol,uFog;uniform float uT,uDen;uniform sampler2D uRef;
   float h(vec2 p){p=fract(p*vec2(.1031,.1030));p+=dot(p,p.yx+33.33);return fract((p.x+p.y)*p.x*43.7);}
   vec3 nd(vec2 p){vec2 i=floor(p),f=fract(p),u=f*f*f*(f*(f*6.-15.)+10.),d=30.*f*f*(f*(f-2.)+1.);float a=h(i),b=h(i+vec2(1,0)),c=h(i+vec2(0,1)),e=h(i+vec2(1,1));return vec3(a+(b-a)*u.x+(c-a)*u.y+(a-b-c+e)*u.x*u.y,d*(vec2(b-a,c-a)+(a-b-c+e)*u.yx));}
   void main(){vec3 V=view_position-vW;float D=length(V);V/=D;vec2 p=vW.xz;vec2 g=vec2(0);float a=.55,f=.045;vec2 w=vec2(.8,.6);float lost=0.;mat2 R=mat2(.8,.6,-.6,.8);
    for(int i=0;i<7;i++){float px=D*.0016*f/max(.06,V.y);float k=1.-smoothstep(.25,.9,px);vec3 n=nd(p*f+w*uT*(.25+f*1.3));g+=a*n.yz*k*.16;lost+=a*(1.-k);a*=.8;f*=1.93;w=R*w;p=p+vec2(13.7,7.1);}
    vec3 N=normalize(vec3(-g.x,1.,-g.y));float nv=max(.02,dot(N,V));float F=.02+.98*pow(1.-nv,5.);F=mix(F,F*.72,clamp(lost,0.,1.));
    vec2 uv=vC.xy/vC.w*.5+.5;uv.y=1.-uv.y;vec2 off=vec2(N.x,abs(N.z)*1.2)*.11*min(1.,60./D+.35);vec3 R0=vec3(0);for(int j=0;j<5;j++){float s=(float(j)-2.)*.006*(1.+lost*3.);R0+=texture2D(uRef,clamp(uv+off+vec2(0.,s),.002,.998)).rgb;}R0*=.2;R0=min(R0,vec3(6.));
    vec3 H=normalize(V+uSun);float r=.1+.16*clamp(lost,0.,1.);float a2=r*r*r*r;float nh=max(0.,dot(N,H));float q=nh*nh*(a2-1.)+1.;float sp=a2/(3.14159*q*q)*.25*F/max(.08,nv);
    vec3 deep=vec3(.006,.045,.075)*(.55+.9*max(0.,uSun.y))*1.6;float sss=pow(max(0.,dot(V,-uSun)),4.)*.05;vec3 body=deep+vec3(.01,.09,.09)*(sss+max(0.,g.x+g.y)*.22);
    vec3 c=mix(body,R0,F)+uSunCol*min(sp,14.);float fg=1.-exp(-pow(D*uDen,2.));gl_FragColor=vec4(mix(c,uFog,fg),1.);}`});
  const e=new pc.Entity('CityWater');e.addComponent('render',{meshInstances:[new pc.MeshInstance(mesh,mat)],castShadows:false,receiveShadows:false});e.setPosition(0,this.seaY+.4,0);game.scene.root.addChild(e);
  mat.setParameter('uRef',rt.colorBuffer);this.wmat=mat;this.wy=this.seaY+.4;this.t=0;return this;
 },
frame(game, dt) {
  if (!this.on) return; this.t += dt; this.n++; const c = game.cam;
  if (this.tour) { this.tour.t += dt; const s = this.tour.t / 15; if (s >= 1) this.fly(game); else { const v = this.at(this.tour.arc(s * 0.86 + 0.14 * s * s * (3 - 2 * s))); c.camera.fov = 56; c.setPosition(...v[0]); c.lookAt(...v[1]); } }
  for (const m of this.movers || []) { const d = ((m.v * this.t + 400) % 800) - 400, x = m.x + Math.sin(m.yaw) * d, z = m.z + Math.cos(m.yaw) * d, r = Math.sin(this.t * 0.9 + m.x); m.e.setLocalPosition(x, this.wy + r * 0.12, z); m.e.setLocalEulerAngles(-1.2 + r * 0.6, m.yaw * 180 / Math.PI, r * 0.8); m.w.setLocalPosition(x, this.wy, z); }
  const p = c.getPosition(), f = c.forward, rc = this.rc; if (this.n % 6 === 1 || this.tour) { const k = this.tour ? 2 : 1; for (const l of this.lod || []) l[0].visible = (l[1] - p.x) ** 2 + (l[2] - p.z) ** 2 + (this.tour ? (p.y) ** 2 : 0) < (l[3] * k) ** 2; } const h = this.wy; if (!rc) return; rc.enabled = p.y < h + 400 && this.n % (this.every || 1) === 0;
  rc.camera.fov = c.camera.fov; rc.camera.aspectRatioMode = pc.ASPECT_MANUAL; rc.camera.aspectRatio = c.camera.aspectRatio; rc.camera.horizontalFov = c.camera.horizontalFov; rc.setPosition(p.x, 2 * h - p.y, p.z); rc.lookAt(p.x + f.x, 2 * h - p.y - f.y, p.z + f.z); this.wmat.setParameter('uT', this.t);
},
grade(game,o={}){const fc=o.fog||this.horizon,app=game.app,d=o.den==null?.00016:o.den;app.scene.fog.type=d?pc.FOG_EXP2:pc.FOG_NONE;app.scene.fog.color=new pc.Color(...fc.map(v=>Math.pow(Math.min(1,v),1/2.2)));app.scene.fog.density=d;const w=this.wmat;if(w){w.setParameter('uSun',this.S);w.setParameter('uSunCol',o.sunCol||[6,4.6,3.2]);w.setParameter('uFog',fc.map(v=>Math.min(1,v)));w.setParameter('uDen',d);}
  const cf=game.cameraFrame;if(cf){cf.vignette.intensity=.18;cf.bloom.intensity=o.bloom||.02;cf.grading.contrast=o.con||1.06;cf.grading.saturation=o.sat||1.05;cf.grading.brightness=1;cf.ssao.intensity=.7;cf.ssao.radius=9;cf.ssao.samples=14;cf.update();}
  game.cam.camera.farClip=26000;game.cam.camera.nearClip=.4;},
looks: {"day":{"el":27,"az":-38,"I":2.5,"col":[1,0.9,0.76],"sky":{"cover":0.5},"den":0.0001,"sunCol":[5,4.2,3.2],"con":1.12,"sat":1.12,"exp":0.92},"golden":{"el":16,"az":-48,"I":2.6,"col":[1,0.83,0.64],"sky":{"cover":0.45,"mie":0.000008},"den":0.0001,"sunCol":[9,5,2.2],"con":1.12,"sat":1.12,"exp":0.84}},
quality(game, mode) { // 'film' for the flyover, 'play' while driving
  const app = game.app, l = app.root.findByName('Light'), L = l.light; let r = app.root.findByName('ReflectSun');
  if (!r) { r = new pc.Entity('ReflectSun'); r.addComponent('light', { type: 'directional', castShadows: false }); app.root.addChild(r); }
  r.setRotation(l.getRotation()); r.light.intensity = L.intensity * 0.85; r.light.color = L.color; r.light.layers = [this.layer.id];
  const film = mode === 'film'; this.every = film ? 1 : 3; L.numCascades = film ? 4 : 3; L.shadowDistance = film ? 1500 : 330; L.shadowResolution = film ? 4096 : 2048;
  const cf = game.cameraFrame; if (cf) { cf.ssao.radius = film ? 9 : 2.4; cf.ssao.intensity = film ? 0.6 : 0.2; cf.grading.contrast = film ? 1.18 : 1.13; cf.grading.brightness = film ? 1 : 1.04; cf.grading.saturation = film ? 0.98 : 0.93; cf.grading.tint = new pc.Color(1.03, 1, 0.95); cf.update(); }
},
at: function(u){const K=this.path,n=K.length-1,x=Math.min(.9999,Math.max(0,u))*n,i=Math.floor(x),t=x-i,q=(j,a,b)=>K[Math.min(n,Math.max(0,j))][a][b],cr=(a,b)=>{const p0=q(i-1,a,b),p1=q(i,a,b),p2=q(i+1,a,b),p3=q(i+2,a,b);return .5*(2*p1+(p2-p0)*t+(2*p0-5*p1+4*p2-p3)*t*t+(3*p1-p0-3*p2+p3)*t*t*t);};return [[0,1,2].map(b=>cr(0,b)),[0,1,2].map(b=>cr(1,b))];},
arc: function(){const n=600,T=[0];let p=this.at(0)[0];for(let i=1;i<=n;i++){const q=this.at(i/n)[0];T.push(T[i-1]+Math.hypot(q[0]-p[0],q[1]-p[1],q[2]-p[2]));p=q;}return s=>{const w=s*T[n];let i=1;while(i<n&&T[i]<w)i++;return (i-1+(w-T[i-1])/(T[i]-T[i-1]))/n;};},
path: [[[900,-22,430],[250,5,-150]],[[600,20,300],[150,-10,-200]],[[290,30,230],[-150,-25,-120]],[[-40,55,330],[-250,-30,40]],[[-330,100,260],[0,-40,60]],[[-400,140,20],[150,-40,130]],[[-330,160,-160],[250,-40,150]],[[60,160,-400],[160,-30,120]],[[420,130,-420],[-100,-40,200]]],
wants(game, td) { return !!(td && td.def && td.def.id === 'monaco' && td.g3dGroup && game.settings.gfx !== 'low' && game.cameraFrame); },
start(game) {
  if (!this.wants(game, game.td)) return;
  this.stop(game); this.on = true; this.t = 0; this.n = 0; const root = game.scene.root;
  for (const n of ['Far Terrain', 'Outer Ground']) { const e = root.findByName(n); if (e) e.enabled = false; }
  this.plan(game); this.info = this.relight(game); this.water(game); this.yachts(game); this.road(game); this.paint(game);
  try { this.blocks(game); this.ground(game); this.finish(game); } catch (e) { console.warn('city blocks', e); }
  for (const n of ['Buildings', 'Stadium Roofs', 'Stadiums', 'Barriers']) for (const e of root.find(x => x.name === n && x.render)) { e.render.castShadows = true; for (const mi of e.render.meshInstances) { mi.material.diffuse = mi.material.diffuse.clone().mulScalar(0.68); mi.material.update(); } }
  this.env(game, game.weather || { tod: 'day', cond: 'sun' });
},
stop(game) {
  this.tour = null; if (!this.on) return; this.on = false; const root = game.app.root;
  if (this.rc) { const rt = this.rc.camera.renderTarget; this.rc.destroy(); if (rt) { rt.destroyTextureBuffers(); rt.destroy(); } this.rc = null; }
  const r = root.findByName('ReflectSun'); if (r) r.destroy();
  const cf = game.cameraFrame; if (cf && this.was) { Object.assign(cf.ssao, this.was.ssao); Object.assign(cf.grading, this.was.grading); cf.vignette.intensity = this.was.vig; cf.update(); }
  game.cam.camera.farClip = 9000; game.cam.camera.nearClip = 0.1; game.app.scene.exposure = 1; if (game.app.scene.fog) game.app.scene.fog.type = pc.FOG_LINEAR;
  const l = root.findByName('Light'); if (l && l.light) { l.light.numCascades = 3; l.light.shadowResolution = 2048; l.light.shadowDistance = 140; l.light.cascadeDistribution = 0.6; l.light.shadowBias = 0.12; l.light.normalOffsetBias = 0.04; }
},
env(game, W) {
  if (!this.on) return; const cf = game.cameraFrame; if (cf && !this.was) this.was = { ssao: { radius: cf.ssao.radius, intensity: cf.ssao.intensity, samples: cf.ssao.samples }, grading: { contrast: cf.grading.contrast, saturation: cf.grading.saturation, brightness: cf.grading.brightness, tint: cf.grading.tint.clone() }, vig: cf.vignette.intensity };
  const clear = W.tod !== 'night' && W.cond !== 'rain';
  if (clear) { const k = this.looks[W.cond === 'cloud' ? 'day' : 'golden']; this.S = this.dir(k.el, k.az); const key = k.el + '|' + k.az;
    if (this.skyKey !== key) { this.skyCache = this.skyCache || {}; const c = this.skyCache[key]; if (c) Object.assign(game.app.scene, c); else { this.sky(game.app, this.S, 1024, 512, Object.assign({ exp: k.exp }, k.sky)); this.skyCache[key] = { envAtlas: game.app.scene.envAtlas, skybox: game.app.scene.skybox }; } this.skyCache[key].h = this.skyCache[key].h || this.horizon; }
    Object.assign(game.app.scene, { envAtlas: this.skyCache[key].envAtlas, skybox: this.skyCache[key].skybox, skyboxMip: 0, skyboxIntensity: 1.25, exposure: k.exp }); this.horizon = this.skyCache[key].h;
    this.sun(game, this.S, k.I, k.col, 420); this.grade(game, { ...k, fog: this.horizon.map(v => v * 0.82) });
  } else { this.S = this.dir(30, -40); const f = W.tod === 'night' ? [0.012, 0.016, 0.03] : [0.32, 0.35, 0.38]; this.grade(game, { fog: f, den: 0.00016, sunCol: W.tod === 'night' ? [0.15, 0.17, 0.22] : [0.2, 0.2, 0.2], con: 1.05, sat: 1.05 }); }
  this.quality(game, this.tour ? 'film' : 'play');
},
road(game) {
  const e = game.scene.root.findByName('Asphalt'); if (!e || !e.render) return; const td = game.td, app = game.app, dev = app.graphicsDevice, mi = e.render.meshInstances[0], P = []; mi.mesh.getPositions(P); const M = new MB(); M.noHF = true; const r = mulberry32(31), K = 18, N = td.N, hw = td.hw;
  const patch = []; for (let k = 0; k < N / 28; k++) patch.push([Math.floor(r() * N), 2 + Math.floor(r() * 9), Math.floor(r() * (K - 5)), 3 + Math.floor(r() * 4), 0.8 + r() * 0.32]);
  const pm = new Float32Array(N * K).fill(1); for (const [i, l, a, w, v] of patch) for (let y = 0; y < l; y++) for (let x = a; x < a + w && x < K; x++) pm[td.idx(i + y) * K + x] = v;
  const slow = new Float32Array(N); for (let i = 0; i < N; i++) { let a = 0; for (let j = -4; j <= 30; j++) a = Math.max(a, Math.abs(td.k[td.idx(i + j)])); slow[i] = Math.min(1, a * 28); }
  const row = (i) => { const o = i * 12; return [[P[o], P[o + 1], P[o + 2]], [P[o + 3], P[o + 4], P[o + 5]]]; }, shade = (i, k) => { const lat = hw - 2 * hw * k / K, d = lat - td.rlo[i], g = Math.exp(-d * d / 2.6) * (0.26 + 0.18 * slow[i]), tr = (Math.exp(-((d - 0.85) ** 2) / 0.1) + Math.exp(-((d + 0.85) ** 2) / 0.1)) * 0.1 * slow[i], ed = Math.pow(Math.abs(lat) / hw, 6) * 0.12, n = Math.sin(i * 0.071 + k) * 0.02 + Math.sin(i * 0.013) * 0.03; return 0.8 - g - tr + ed + n; };
  for (let i = 0; i < N; i++) { const [a, b] = row(i), [c, d] = row(td.idx(i + 1)), l = (p, q, t) => [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t, p[2] + (q[2] - p[2]) * t], j = td.idx(i + 1); for (let k = 0; k < K; k++) { const la = Math.abs(hw - 2 * hw * (k + 0.5) / K); if (la > hw * 0.5) { const pp = l(l(a, b, (k + 0.5) / K), l(c, d, (k + 0.5) / K), 0.5); let hit = false; for (let w = -26; w <= 26 && !hit; w++) { const c0 = td.c[td.idx(i + w)]; if (Math.hypot(c0[0] - pp[0], c0[1] - pp[2]) < la - 0.55) hit = true; } if (hit) continue; } const f = pm[i * K + k], q = [l(a, b, k / K), l(a, b, (k + 1) / K), l(c, d, (k + 1) / K), l(c, d, k / K)], s = [shade(i, k), shade(i, k + 1), shade(j, k + 1), shade(j, k)].map(v => clamp(v * f, 0.1, 1) * 255), b0 = M.count; q.forEach((v, n) => M._v(v[0], v[1], v[2], 0, 1, 0, [s[n], s[n], s[n]], v[0] / 3, v[2] / 3)); M.i.push(b0, b0 + 1, b0 + 2, b0, b0 + 2, b0 + 3); } }
  for (let o = N * 12; o < P.length; o += 12) { const b0 = M.count; for (let n = 0; n < 4; n++) M._v(P[o + n * 3], P[o + n * 3 + 1], P[o + n * 3 + 2], 0, 1, 0, [190, 190, 190], P[o + n * 3] / 3, P[o + n * 3 + 2] / 3); M.i.push(b0, b0 + 1, b0 + 2, b0, b0 + 2, b0 + 3); }
  for (const lat of [hw / 3, -hw / 3]) for (let i = 0; i < N; i++) { const a = td.pointAt(i, lat - 0.02), b = td.pointAt(i, lat + 0.02), c = td.pointAt(td.idx(i + 1), lat + 0.02), d = td.pointAt(td.idx(i + 1), lat - 0.02), y = td.h[i] + 0.023, y2 = td.h[td.idx(i + 1)] + 0.023, V = [[b[0], y, b[1]], [a[0], y, a[1]], [d[0], y2, d[1]], [c[0], y2, c[1]]], b0 = M.count; V.forEach(v => M._v(v[0], v[1], v[2], 0, 1, 0, [150, 150, 153], v[0] / 3, v[2] / 3)); M.i.push(b0, b0 + 1, b0 + 2, b0, b0 + 2, b0 + 3); }
  const m = this.skin(makeMaterial({ gloss: 0.4 }), dev, 'asphalt', 0.75); m.diffuse = new pc.Color(1.85, 1.8, 1.72); m.update(); mi.mesh = M.toMesh(dev, true); mi.material = m; const rb = game.scene.root.findByName('Rubber'); if (rb) rb.enabled = false;
  this.tidy(game);
},
paint(game) {
  const seen = new Set(), do1 = (root) => root && root.forEach(x => { if (!x.render) return; for (const mi of x.render.meshInstances) { const m = mi.material; if (seen.has(m)) continue; seen.add(m);
    if (/^(body|Front Wing|Rear Wing|flapMesh)$/.test(x.name)) { m.gloss = 0.86; m.metalness = 0.28; m.clearCoat = 1; m.clearCoatGloss = 0.97; this.grime(m, 'car'); m.update(); }
    else if (x.name === 'tyre') { m.gloss = 0.22; m.diffuse = new pc.Color(0.42, 0.42, 0.43); m.update(); } } });
  do1(game.model); for (const a of game.ai || []) do1(a.model);
  const f = game.scene.root.findByName('CatchFence'); if (f && f.render && !f._fine) { f._fine = 1; const m = f.render.meshInstances[0].material; m.opacityMapTiling = new pc.Vec2(5, 5); m.diffuse = new pc.Color(0.3, 0.31, 0.33); m.alphaTest = 0; m.opacity = 0.85; m.blendType = pc.BLEND_NORMAL; m.depthWrite = false; m.update(); }
},
yachtMesh(dev, tiers) {
  const A = { P: [], C: [], I: [] }, B = { P: [], C: [], I: [] }; const white = [236, 238, 240], navy = [22, 30, 46], teak = [150, 112, 74], glass = [14, 18, 24], grey = [196, 200, 204];
  const strip = (M, a, b, col) => { const n = a.length, s = M.P.length / 3; for (const r of [a, b]) for (const p of r) { M.P.push(...p); M.C.push(...col, 255); } for (let i = 0; i < n - 1; i++) M.I.push(s + i, s + n + i, s + i + 1, s + i + 1, s + n + i, s + n + i + 1); };
  const cap = (M, ring, col) => { const s = M.P.length / 3; let x = 0, y = 0, z = 0; for (const p of ring) { x += p[0]; y += p[1]; z += p[2]; } M.P.push(x / ring.length, y / ring.length, z / ring.length); M.C.push(...col, 255); for (const p of ring) { M.P.push(...p); M.C.push(...col, 255); } for (let i = 1; i < ring.length; i++) M.I.push(s, s + i, s + i + 1); };
  const beam = tiers > 1 ? 0.098 : 0.14, H = tiers > 1 ? 0.075 : 0.1; // hull
  const half = (z, f) => { const bow = 0.5 - (1 - f) * 0.07, t = Math.max(0, (z + 0.1) / (bow + 0.1)); return z > bow ? 0 : beam * (0.8 + 0.2 * f) * Math.pow(Math.max(0, 1 - Math.pow(t, 2.3)), 0.8) * (z < -0.3 ? 0.93 + 0.07 * (z + 0.5) / 0.2 : 1); };
  const ring = (f, y) => { const R = [], n = 26; for (let i = 0; i <= n; i++) { const z = -0.5 + (1 - (1 - f) * 0.07) * i / n; R.push([half(z, f), y + H * 0.42 * f * Math.pow(Math.max(0, z + 0.1), 1.6) * 2, z]); } const L = R.slice().reverse().map(p => [-p[0], p[1], p[2]]); return [...R, ...L, R[0]]; };
  const lv = [[0, -0.03, navy], [0.25, H * 0.18, navy], [0.3, H * 0.2, white], [0.6, H * 0.55, white], [1, H, white]]; for (let i = 0; i < lv.length - 1; i++) strip(A, ring(lv[i][0], lv[i][1]), ring(lv[i + 1][0], lv[i + 1][1]), lv[i][2]);
  const wl = ring(0.62, H * 0.57).map(p => [p[0] * 1.012, p[1], p[2]]), wh = ring(0.78, H * 0.74).map(p => [p[0] * 1.012, p[1], p[2]]); if (tiers > 1) { strip(B, wl.slice(7, 19), wh.slice(7, 19), glass); strip(B, wl.slice(34, 47), wh.slice(34, 47), glass); }
  cap(A, ring(0.97, H * 0.97), teak);
  const plan = (z0, z1, w, y, inset) => { const R = [], n = 20; for (let i = 0; i <= n; i++) { const a = -Math.PI / 2 + Math.PI * i / n; const c = Math.cos(a), s = Math.sin(a), e = 0.55; R.push([w * Math.sign(s) * Math.pow(Math.abs(s), e) * (1 - inset * 0.3), y, z1 - inset * 0.05 - (z1 - z0) * 0.42 * (1 - Math.pow(Math.abs(c), e))]); } R.push([w * 0.96, y, z0], [-w * 0.96, y, z0], R[0]); return R; };
  let y = H, z0 = -0.36, z1 = tiers > 1 ? 0.24 : 0.14, w = beam * 0.86; const th = tiers > 1 ? 0.042 : 0.075;
  for (let k = 0; k < tiers; k++) { const a = plan(z0, z1, w, y, 0), b = plan(z0, z1, w, y + th * 0.3, 0.1), c = plan(z0, z1, w, y + th * 0.82, 0.8), d = plan(z0 - 0.05, z1 - 0.012, w * 1.06, y + th * 0.82, 0.7), f = plan(z0 - 0.05, z1 - 0.012, w * 1.06, y + th, 0.75); strip(A, a, b, white); strip(B, b, c, glass); strip(A, d, f, white); cap(A, f, k === tiers - 1 ? white : teak); cap(A, d, grey); y += th; z0 += 0.075; z1 -= 0.085; w *= 0.86; }
  const pole = (x, z, r, y0, y1, dz) => { const q = (yy, o) => [0, 1, 2, 3, 4].map(i => [x + r * Math.cos(i * Math.PI / 2), yy, z + o + r * Math.sin(i * Math.PI / 2)]); strip(A, q(y0, 0), q(y1, dz), white); }; if (tiers > 1) { pole(w * 0.5, z0 + 0.03, 0.005, y, y + 0.05, -0.025); pole(-w * 0.5, z0 + 0.03, 0.005, y, y + 0.05, -0.025); pole(0, z0 + 0.01, 0.003, y, y + 0.11, -0.02); }
  return [A, B].map(M => { const N = pc.calculateNormals(M.P, M.I), m = new pc.Mesh(dev); m.setPositions(M.P); m.setNormals(N); m.setColors32(new Uint8Array(M.C)); m.setIndices(M.I); m.update(pc.PRIMITIVE_TRIANGLES); return m; });
},
yachts(game) {
  const dev = game.app.graphicsDevice, root = new pc.Entity('CityYachts'); game.scene.root.addChild(root);
  const gel = makeMaterial({ gloss: 0.8, clearCoat: true }); gel.diffuse = new pc.Color(0.72, 0.73, 0.75); gel.update(); const gl = makeMaterial({ gloss: 0.95, metal: 0.5 }), kinds = [1, 2, 3].map(t => this.yachtMesh(dev, t));
  const put = (x, z, len, yaw, wid) => { const k = kinds[len > 42 ? 2 : len > 20 ? 1 : 0], e = new pc.Entity('yacht'); e.addComponent('render', { meshInstances: [new pc.MeshInstance(k[0], gel), new pc.MeshInstance(k[1], gl)], castShadows: true, layers: [pc.LAYERID_WORLD, this.layer.id] }); const ws = wid ? clamp(wid / (len * (len > 20 ? 0.196 : 0.28)), 0.75, 1.35) : 1; e.setLocalScale(len * ws, len, len); e.setLocalPosition(x, this.wy, z); e.setLocalEulerAngles(0, yaw * 180 / Math.PI, 0); root.addChild(e); return e; };
  const td = game.td, dry = b => { for (const t of [-0.45, -0.2, 0, 0.2, 0.45]) for (const o of [-0.1, 0.1]) { const x = b.x + Math.sin(b.yaw) * b.len * t + Math.cos(b.yaw) * b.len * o, z = b.z + Math.cos(b.yaw) * b.len * t - Math.sin(b.yaw) * b.len * o; if (this.H(x, z) > this.wy + 1.5) return true; for (let i = 0; i < td.N; i += 3) if ((td.c[i][0] - x) ** 2 + (td.c[i][1] - z) ** 2 < 256) return true; } return false; };
  let i = 0; for (const b of this.boats) if (!dry(b)) put(b.x, b.z, b.len, b.yaw + (++i % 2 ? Math.PI : 0), b.wid);
  // a few under way, with foam behind them
  const foam = canvasTex(game.app, 128, 512, (g, W, H) => { const r = mulberry32(5); g.clearRect(0, 0, W, H); for (let n = 0; n < 5200; n++) { const v = Math.pow(r(), 1.35), side = r() < 0.5 ? -1 : 1, edge = r() < 0.62, x = W / 2 + (edge ? side * (0.06 + v * 0.38) * W + (r() - 0.5) * W * 0.07 * (0.4 + v) : (r() - 0.5) * W * 0.2 * (1 - v * 0.5)), a = (1 - v) * (edge ? 0.5 : 0.34); g.fillStyle = 'rgba(255,255,255,' + a + ')'; g.beginPath(); g.arc(x, v * H, 0.8 + r() * 2.6, 0, 7); g.fill(); } }, false);
  const wm = new pc.StandardMaterial(); wm.diffuse = new pc.Color(0.9, 0.93, 0.95); wm.opacityMap = foam; wm.opacityMapChannel = 'a'; wm.blendType = pc.BLEND_NORMAL; wm.depthWrite = false; wm.gloss = 0.2; wm.update();
  this.movers = [[620, 330, 46, -2.2, 7], [470, 120, 18, 0.5, 11], [820, 60, 64, -1.1, 6], [360, 330, 12, 2.5, 13], [980, 420, 30, -1.9, 9]].map(([x, z, len, yaw, v]) => { const e = put(x, z, len, yaw), w = new pc.Entity('wake'), M = new pc.Mesh(dev), L = len * 4.2, B = len * 1.5; M.setPositions([-B / 2, 0.1, len * 0.3, B / 2, 0.1, len * 0.3, B / 2, 0.1, -L, -B / 2, 0.1, -L]); M.setNormals([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]); M.setUvs(0, [0, 0, 1, 0, 1, 1, 0, 1]); M.setIndices([0, 1, 2, 0, 2, 3]); M.update(pc.PRIMITIVE_TRIANGLES); w.addComponent('render', { meshInstances: [new pc.MeshInstance(M, wm)], castShadows: false }); w.setLocalEulerAngles(0, yaw * 180 / Math.PI, 0); root.addChild(w); wm.cull = pc.CULLFACE_NONE; return { e, w, x, z, yaw, v }; });
},
fly(game) { this.tour = this.tour ? null : { t: 0, arc: this.arc() }; const h = game.hud && game.hud.root; if (h) h.style.opacity = this.tour ? 0 : 1; this.quality(game, this.tour ? 'film' : 'play'); if (!this.tour) game.camInit = false; },
finer(td) {
  const c = 2, n = 700, O = -700, D = new Float32Array(n * n), fix = new Uint8Array(n * n), bank = this.bank = new Uint8Array(n * n), g = new SpatialGrid(40); for (let i = 0; i < td.N; i++) g.add(td.c[i][0], td.c[i][1], i); const tight = new Uint8Array(td.N); for (let i = 0; i < td.N; i++) if (Math.abs(td.k[i]) > 1 / 14) for (let q = -18; q <= 18; q++) tight[td.idx(i + q)] = 1; const ss = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
  for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) { const x = O + i * c, z = O + j * c, bg = hfSample(td.hf, x, z), S = []; for (const k of g.near(x, z)) { const p = td.c[k], q = td.n[k], dx = x - p[0], dz = z - p[1], d2 = dx * dx + dz * dz; if (d2 > 1600) continue; const la = dx * q[0] + dz * q[1], sg = la > 0 ? 1 : -1; let w = td.wallOff[sg > 0 ? 0 : 1][k] + 1; if (!isNaN(td.pitLat[k]) && Math.sign(td.pitLat[k]) === sg) w = Math.max(w, Math.abs(td.pitLat[k]) + td.pitHalf + 1.5); const d = Math.sqrt(d2) - w; let e = null; for (const s of S) if (Math.min(Math.abs(s.k - k), td.N - Math.abs(s.k - k)) < 40) { e = s; break; } if (!e) S.push({ k, d, r: d2 }); else if (d2 < e.r) { e.k = k; e.d = d; e.r = d2; } }
    if (!S.length) { D[j * n + i] = bg; continue; } let m = 1e9, W = 0, H = 0, on = null, lo = 1e9; for (const s of S) { lo = Math.min(lo, td.h[s.k]); s.raw = s.d; } for (const s of S) { if (S.length > 1) s.d += td.h[s.k] > lo + 2 ? 0.9 : -1.3; s.d = Math.max(0, s.d); if (s.d < m) m = s.d; if (s.d <= 0 && (!on || td.h[s.k] < td.h[on.k])) on = s; const w = 1 / (s.d * s.d + 0.05); W += w; H += w * td.h[s.k]; } if (on) fix[j * n + i] = 1; let hair = null; { const s = on || S.reduce((a, b) => b.d < a.d ? b : a); if (tight[s.k] && s.raw < 4 && s.raw > -1.6) { hair = td.h[s.k]; for (const k of g.near(x, z)) { const q = Math.min(Math.abs(k - s.k), td.N - Math.abs(k - s.k)); if (q > 12 && q < 40 && Math.hypot(td.c[k][0] - x, td.c[k][1] - z) < td.hw + 5.5) hair = Math.min(hair, td.h[k]); } if (hair > td.h[s.k] - 0.3) hair = null; } } let env = 1e9, up = -1e9; for (const s of S) { const q = Math.max(0, s.raw); env = Math.min(env, td.h[s.k] + 0.3 * q + Math.max(0, q - 22)); up = Math.max(up, td.h[s.k]); } const bk = up - lo > 2.2; if (bk) bank[j * n + i] = 1; D[j * n + i] = on ? td.h[on.k] - (on.raw < -2.2 ? 0.6 : 0.1) : (H / W - 0.06) * (1 - ss(5, 26, m)) + bg * ss(5, 26, m); if (bk && !on) D[j * n + i] = Math.min(D[j * n + i], env); if (hair != null) { D[j * n + i] = hair - 0.1; fix[j * n + i] = 1; } }
  for (let it = 0; it < 5; it++) { const B = D.slice(); for (let j = 1; j < n - 1; j++) for (let i = 1; i < n - 1; i++) { const k = j * n + i; if (fix[k]) continue; let w = 0, q = 0; for (const o of [0, 1, -1, n, -n, n + 1, n - 1, 1 - n, -1 - n]) { if (fix[k + o] && Math.abs(B[k + o] - B[k]) > 1.2) continue; q += B[k + o]; w++; } D[k] = q / w; } }
  this.fine = { x0: O, z0: O, cell: c, nx: n, nz: n, data: D };
},
H(x, z) { return this.fine && Math.abs(x) < 698 && Math.abs(z) < 698 ? hfSample(this.fine, x, z) : hfSample(HF, x, z); },
lin(m) { for (let i = 0; i < m.c.length; i++) if (i % 4 !== 3) m.c[i] = Math.pow(clamp(m.c[i], 0, 255) / 255, 2.2) * 255; return m; },
plan(game) {
  this.finer(game.td);
  const td = game.td, G = 1400, O = -700, Z = new Int16Array(G * G), cell = (x, z) => { const i = Math.floor(x - O), j = Math.floor(z - O); return i < 0 || j < 0 || i >= G || j >= G ? -1 : j * G + i; };
  const dT = (x, z) => { let b = 1e9; for (let i = 0; i < td.N; i += 3) { const c = td.c[i], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < b) b = d; } return Math.sqrt(b); };
  for (let i = 0; i < td.N; i += 3) { const c = td.c[i], R = i > 135 && i < 275 ? 105 : 48; for (let z = -R; z <= R; z++) for (let x = -R; x <= R; x++) if (x * x + z * z < R * R) { const k = cell(c[0] + x, c[1] + z); if (k >= 0) Z[k] = 1; } }
  // buildings that touch the barriers, a stand or the pits: slide those walls back until they clear, then rebuild them too
  const extra = []; this.keep = []; for (const D of td.bldsDrop || []) { if (D.m >= 5) { continue; } let sides = 0, P = []; const S = D.P, N = S.length; for (let i = 0; i < N; i++) { const a = S[i], b = S[(i + 1) % N], l = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(1, Math.ceil(l / 9)); for (let k = 0; k < n; k++) P.push([a[0] + (b[0] - a[0]) * k / n, a[1] + (b[1] - a[1]) * k / n]); }
    P = P.map(p => { let b = 1e9, j = 0; for (let i = 0; i < td.N; i++) { const c = td.c[i], d = (c[0] - p[0]) ** 2 + (c[1] - p[1]) ** 2; if (d < b) { b = d; j = i; } } if (b > 3600) return p; const c = td.c[j], n = td.n[j], la = (p[0] - c[0]) * n[0] + (p[1] - c[1]) * n[1], sg = la > 0 ? 1 : -1, w = td.wallOff[sg > 0 ? 0 : 1][j]; if (Math.abs(la) < w + 12) sides |= sg > 0 ? 1 : 2; let need = w + 2.2; for (const st of td.stands || []) if (st.side === sg && td.fwd(st.from, j) <= td.fwd(st.from, st.to) + 4) need = w + 20; if (!isNaN(td.pitLat[j]) && Math.sign(td.pitLat[j]) === sg) need = Math.max(need, Math.abs(td.pitLat[j]) + td.pitHalf + 19); return Math.abs(la) >= need ? p : [c[0] + n[0] * sg * need, c[1] + n[1] * sg * need]; });
    let up; if (sides === 3) { for (let i = 0; i < td.N; i++) if (pointInPoly(td.c[i][0], td.c[i][1], D.P)) up = i < 296 || i > 496 ? 1e9 : Math.max(up ?? -1e9, td.h[i] + 7.4); if (up > 1e8) continue; if (up != null) P = S.map(p => [p[0], p[1]]); } P = P.filter((p, i) => { const q = P[(i + 1) % P.length]; return Math.hypot(p[0] - q[0], p[1] - q[1]) > 0.6; }); if (P.length < 3) continue; let A = 0; for (let i = 0; i < P.length; i++) { const p = P[i], q = P[(i + 1) % P.length]; A += p[0] * q[1] - q[0] * p[1]; } A /= 2; if (A < 0) { P.reverse(); A = -A; } if (A < 30) continue; let lo = 1e9; for (const p of P) lo = Math.min(lo, this.H(p[0], p[1])); extra.push({ P, A, up, y1: Math.max(lo + (D.h || 13), up == null ? -1e9 : up + 7), col: [226, 206, 172] }); }
  const fill = (P, v) => { let a = 1e9, b = -1e9, c = 1e9, d = -1e9; for (const p of P) { a = Math.min(a, p[0]); b = Math.max(b, p[0]); c = Math.min(c, p[1]); d = Math.max(d, p[1]); } for (let x = Math.floor(a); x <= b; x++) for (let z = Math.floor(c); z <= d; z++) if (pointInPoly(x + 0.5, z + 0.5, P)) { const k = cell(x + 0.5, z + 0.5); if (k >= 0) Z[k] = v; } };
  const near = []; for (const B of [...(td.blds || []), ...extra]) { let d = 1e9; for (let i = 0; i < B.P.length; i++) { const p = B.P[i], q = B.P[(i + 1) % B.P.length]; d = Math.min(d, dT(p[0], p[1]), dT((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)); } let d2 = 1e9; for (let i = 135; i < 275; i += 4) d2 = Math.min(d2, Math.hypot(td.c[i][0] - B.P[0][0], td.c[i][1] - B.P[0][1])); { for (let i = 292; i < 500; i++) for (const o of [0, -1, 1]) { const w = o ? td.wallOff[o > 0 ? 0 : 1][i] + 1.2 : 0, p = td.pointAt(i, o * w); if (pointInPoly(p[0], p[1], B.P)) { B.up = Math.max(B.up ?? -1e9, td.h[i] + 8.2); break; } } } if ((d < 170) && B.A > 25) near.push({ ...B, wall: [0, 0, 0, 0], roof: [0, 0, 0, 0], ys: [] }); }
  near.forEach((B, n) => fill(B.P, n + 2));
  for (let it = 0; it < 4; it++) { const C = Z.slice(); for (let j = 1; j < G - 1; j++) for (let i = 1; i < G - 1; i++) { const k = j * G + i; if (C[k] >= 2) continue; const m = Math.max(C[k - 1], C[k + 1], C[k - G], C[k + G]); if (m >= 2) Z[k] = m; } }
  this.solid = new Uint8Array(G * G); for (let k = 0; k < G * G; k++) if (Z[k] >= 2) this.solid[k] = 1;
  for (const P of this.keep) fill(P, -1); // buildings the track runs through or under keep their scan
  this.zone = Z; this.zcell = cell; this.near = near; this.greens = [];
},
dropTri(P, U, a, b, c, px, W, H, sy, td) {
  const x = (P[a * 3] + P[b * 3] + P[c * 3]) / 3, z = (P[a * 3 + 2] + P[b * 3 + 2] + P[c * 3 + 2]) / 3, k = this.zcell(x, z); if (k < 0) return false; const v = this.zone[k]; if (v < 1) return false;
  const y = Math.max(P[a * 3 + 1], P[b * 3 + 1], P[c * 3 + 1]), g = this.H(x, z); if (g < sy + 1.2) return false;
  const im = px(), u = (U[a * 2] + U[b * 2] + U[c * 2]) / 3, w = (U[a * 2 + 1] + U[b * 2 + 1] + U[c * 2 + 1]) / 3, o = (Math.min(H - 1, Math.max(0, Math.floor(w * H))) * W + Math.min(W - 1, Math.max(0, Math.floor(u * W)))) * 4, r = im[o], gg = im[o + 1], bb = im[o + 2], green = gg > r * 1.02 && gg > bb * 1.08;
  if (v === 1) { if (green && y > g + 2.5) this.greens.push(x, z, y - g); return true; }
  const B = this.near[v - 2], ux = P[b * 3] - P[a * 3], uy = P[b * 3 + 1] - P[a * 3 + 1], uz = P[b * 3 + 2] - P[a * 3 + 2], vx = P[c * 3] - P[a * 3], vy = P[c * 3 + 1] - P[a * 3 + 1], vz = P[c * 3 + 2] - P[a * 3 + 2], nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx, ar = Math.hypot(nx, ny, nz) / 2 || 1e-6, up = ny / (2 * ar), lum = r + gg + bb;
  if (up > 0.75 && y > g + 2.5) { if (!green) B.ys.push([y, ar]); if (lum > 120 && !green) { B.roof[0] += r * ar; B.roof[1] += gg * ar; B.roof[2] += bb * ar; B.roof[3] += ar; } } else if (Math.abs(up) < 0.45 && lum > 300 && !green) { B.wall[0] += r * ar; B.wall[1] += gg * ar; B.wall[2] += bb * ar; B.wall[3] += ar; }
  return true;
},
tex(dev, n) {
  this._tex = this._tex || {}; if (!this._tex[n]) this._tex[n] = new Promise((ok, no) => { const im = new Image(); im.crossOrigin = 'anonymous'; im.onload = () => { const t = new pc.Texture(dev, { width: im.width, height: im.height, format: pc.PIXELFORMAT_RGBA8, mipmaps: true, anisotropy: 16, minFilter: pc.FILTER_LINEAR_MIPMAP_LINEAR, magFilter: pc.FILTER_LINEAR, addressU: pc.ADDRESS_REPEAT, addressV: pc.ADDRESS_REPEAT }); t.setSource(im); ok(t); }; im.onerror = no; im.src = this.assets + n; }); return this._tex[n];
},
skin(m, dev, name, bump) { Promise.all([this.tex(dev, name + '.jpg'), this.tex(dev, name + '-normal.jpg')]).then(([d, n]) => { m.diffuseMap = d; m.normalMap = n; m.bumpiness = bump; m.update(); }).catch(() => console.warn('texture missing', name)); return m; },
blocks(game) {
  const td = game.td, app = game.app, dev = app.graphicsDevice, root = new pc.Entity('CityBlocks'); game.scene.root.addChild(root); const hf = (x, z) => this.H(x, z);
  const W = new MB(), R = new MB(), F = new MB(), L = new MB(), A = new MB(), Q = new MB(); for (const m of [W, R, F, L, A, Q]) m.noHF = true;
  const near = (x, z) => { let b = 1e9, bi = 0; for (let i = 0; i < td.N; i += 4) { const c = td.c[i], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < b) { b = d; bi = i; } } return [Math.sqrt(b), bi]; };
  const SH = [[70, 92, 78], [86, 104, 122], [120, 84, 60], [150, 156, 150], [60, 78, 96], [168, 160, 146]], AW = [[150, 40, 36], [40, 78, 66], [36, 58, 92], [206, 190, 160], [60, 60, 64]];
  let nw = 0; // the Casino, found by its real position
  const OD = osmData(td), sc = td._sc || 1, gx = (7.4284 - OD.lon0) * Math.cos(OD.lat0 * Math.PI / 180) * 111320 * sc, gz = -(43.7392 - OD.lat0) * 110540 * sc; let cas = null, cb = 70; for (const B of this.near) { let x = 0, z = 0; for (const p of B.P) { x += p[0]; z += p[1]; } const d = Math.hypot(x / B.P.length - gx, z / B.P.length - gz); if (B.A > 900 && d < cb) { cb = d; cas = B; } }
  this.near.forEach((B, id) => { const r = mulberry32(id * 7919 + 13), P = B.P; let lo = 1e9, hi = -1e9; for (const p of P) { const h = hf(p[0], p[1]); lo = Math.min(lo, h); hi = Math.max(hi, h); } if (B.up != null) { lo = B.up; hi = lo + 0.1; }
    let y1 = B.y1; if (B.ys.length) { B.ys.sort((a, b) => a[0] - b[0]); let T = 0, s = 0; for (const q of B.ys) T += q[1]; for (const q of B.ys) { s += q[1]; if (s > T * 0.6) { y1 = q[0]; break; } } } if (y1 < hi + 3) y1 = Math.max(B.y1, hi + 3.4);
    const cx = P.reduce((q, p) => q + p[0], 0) / P.length, cz = P.reduce((q, p) => q + p[1], 0) / P.length, ci = near(cx, cz)[1], casino = B === cas, grand = casino || ci > 1540 || ci < 100, blvd = ci > 1060 && ci < 1320;
    const H = y1 - lo, modern = !casino && (H > (grand ? 38 : blvd ? 20 : 28) || (!grand && H > 13 && r() < 0.35)), fl = modern ? 3.05 : 3.45, bay = modern ? 3.6 : 3.15;
    let col = B.wall[3] > 5 ? [0, 1, 2].map(i => B.wall[i] / B.wall[3]) : B.col; { const m = (col[0] + col[1] + col[2]) / 3, t = modern ? 176 : 170; const pal = (grand ? [[240, 226, 196], [244, 234, 214], [234, 214, 180], [246, 240, 228]] : modern ? [[240, 232, 216], [232, 220, 200], [244, 242, 236], [222, 206, 184]] : [[236, 208, 160], [232, 190, 142], [226, 172, 142], [238, 224, 196], [222, 196, 150], [240, 214, 178], [214, 160, 124]]), pk = pal[Math.floor(r() * pal.length)], mix = modern ? 0.45 : grand ? 0.7 : 0.6; col = col.map((v, i) => clamp((t + (v - m) * 1.9) * (1 - mix) + pk[i] * mix * 0.92, 70, 220)); }
    let rc = B.roof[3] > 5 ? [0, 1, 2].map(i => B.roof[i] / B.roof[3]) : [150, 146, 140]; if (casino) rc = [104, 146, 130]; const red = !casino && rc[0] > rc[2] * 1.22 || (!modern && r() < 0.35), sh = SH[Math.floor(r() * SH.length)], aw = AW[Math.floor(r() * AW.length)], trim = col.map(v => Math.min(250, v * 1.12)), hasSh = !modern && r() < 0.75, glassRail = modern && r() < 0.5, shop = r() < 0.7;
    const ga = lo - (B.up != null ? 0 : 1.5), nf = Math.max(1, Math.round((y1 - lo - 0.4) / fl)), fh = (y1 - lo - 0.4) / nf;
    for (let e = 0; e < P.length; e++) { const a = P[e], b = P[(e + 1) % P.length], dx = b[0] - a[0], dz = b[1] - a[1], len = Math.hypot(dx, dz); if (len < 0.1) continue; const ex = -dx / len, ez = -dz / len, nx = dz / len, nz = -dx / len;
      const at = (s, y, o) => [b[0] + ex * s + nx * o, y, b[1] + ez * s + nz * o], rect = (m, s0, y0, s1, yy, o, c, uv) => m.quad(at(s0, y0, o), at(s1, y0, o), at(s1, yy, o), at(s0, yy, o), c, uv || [[s0 / 3, y0 / 3], [s1 / 3, y0 / 3], [s1 / 3, yy / 3], [s0 / 3, yy / 3]]);
      const slab = (m, s0, y0, s1, yy, o0, o1, c) => { rect(m, s0, y0, s1, yy, o1, c); m.quad(at(s0, yy, o1), at(s1, yy, o1), at(s1, yy, o0), at(s0, yy, o0), c); m.quad(at(s0, y0, o0), at(s1, y0, o0), at(s1, y0, o1), at(s0, y0, o1), c); m.quad(at(s0, y0, o0), at(s0, y0, o1), at(s0, yy, o1), at(s0, yy, o0), c); m.quad(at(s1, y0, o1), at(s1, y0, o0), at(s1, yy, o0), at(s1, yy, o1), c); };
      const mx = (a[0] + b[0]) / 2, mz = (a[1] + b[1]) / 2, [dt, ti] = near(mx, mz), tc = td.c[ti], face = ((tc[0] - mx) * nx + (tc[1] - mz) * nz) / (dt || 1), rich = dt < 95 && face > -0.25 && len > 2.2, n = rich ? Math.max(1, Math.round((len - 0.8) / bay)) : 0, gy = Math.min(...[0.1, 0.3, 0.5, 0.7, 0.9].map(t => hf(a[0] + dx * t + nx * 1.2, a[1] + dz * t + nz * 1.2)));
      if (!n) { rect(W, 0, ga, len, y1, 0, col); if (len > 4) { const k = Math.floor(len / bay); for (let f = 0; f < nf; f++) { const y = lo + 0.4 + f * fh; if (y + 0.8 < gy) continue; for (let i = 0; i < k; i++) { const c = (i + 0.5) * len / k; rect(L, c - 0.6, y + 0.9, c + 0.6, y + 2.5, 0.03, [26, 32, 40]); } } } if (dt < 110) slab(F, -0.15, y1 - 0.25, len + 0.15, y1 + 0.05, 0, 0.25, trim); continue; }
      const m0 = (len - n * bay) / 2, bw = m0 > 0 ? bay : len / n, off = m0 > 0 ? m0 : 0; if (off > 0.01) { rect(W, 0, ga, off, y1, 0, col); rect(W, len - off, ga, len, y1, 0, col); } rect(W, off, ga, len - off, lo + 0.4, 0, col.map(v => v * 0.82));
      for (let f = 0; f < nf; f++) { const y = lo + 0.4 + f * fh, top = y + fh, street = shop && gy > y - 1.8 && gy <= y + 1.7 && dt < 60, under = top - 1 < gy;
        for (let i = 0; i < n; i++) { const s0 = off + i * bw, s1 = s0 + bw, c = (s0 + s1) / 2; if (under) { rect(W, s0, y, s1, top, 0, col); continue; }
          const ww = Math.min(bw - 0.5, street ? bw - 0.55 : modern ? 2.6 : 1.12), wy0 = street ? Math.max(y + 0.25, gy + 0.25) : modern ? y + 0.12 : (f % 1 === 0 && r() < 0.0 ? y : y + 0.55), wy1 = Math.min(top - 0.4, street ? wy0 + 2.6 : modern ? y + 2.45 : y + 2.65), a0 = c - ww / 2, a1 = c + ww / 2, D = street ? 0.3 : modern ? 0.35 : 0.2; if (wy1 - wy0 < 0.8) { rect(W, s0, y, s1, top, 0, col); continue; } nw++;
          rect(W, s0, y, a0, top, 0, col); rect(W, a1, y, s1, top, 0, col); rect(W, a0, y, a1, wy0, 0, col); rect(W, a0, wy1, a1, top, 0, col);
          const dk = col.map(v => v * 0.86); F.quad(at(a0, wy0, 0), at(a0, wy0, -D), at(a0, wy1, -D), at(a0, wy1, 0), dk); F.quad(at(a1, wy0, -D), at(a1, wy0, 0), at(a1, wy1, 0), at(a1, wy1, -D), dk); F.quad(at(a0, wy0, 0), at(a1, wy0, 0), at(a1, wy0, -D), at(a0, wy0, -D), trim); F.quad(at(a0, wy1, -D), at(a1, wy1, -D), at(a1, wy1, 0), at(a0, wy1, 0), dk);
          const q = r(), gc = q < 0.16 ? [150, 140, 122] : q < 0.3 ? [84, 80, 74] : [20 + q * 22, 27 + q * 24, 36 + q * 26]; rect(L, a0, wy0, a1, wy1, -D + 0.02, gc);
          if (dt < 75) { const fc = street ? [44, 46, 50] : modern ? [206, 208, 210] : [232, 230, 224], fw = 0.06, fo = -D + 0.06; rect(Q, a0, wy0, a0 + fw, wy1, fo, fc); rect(Q, a1 - fw, wy0, a1, wy1, fo, fc); rect(Q, a0, wy1 - fw, a1, wy1, fo, fc); rect(Q, a0, wy0, a1, wy0 + fw, fo, fc); rect(Q, c - fw / 2, wy0, c + fw / 2, wy1, fo, fc); if (!modern && !street) rect(Q, a0, wy0 + (wy1 - wy0) * 0.62, a1, wy0 + (wy1 - wy0) * 0.62 + 0.05, fo, fc); }
          if (street) { if (r() < 0.55) { const h = wy1 + 0.15; F.quad(at(a0 - 0.1, h - 0.65, 1.35), at(a1 + 0.1, h - 0.65, 1.35), at(a1 + 0.1, h, 0.02), at(a0 - 0.1, h, 0.02), aw); rect(F, a0 - 0.1, h - 0.9, a1 + 0.1, h - 0.65, 1.35, aw.map(v => v * 0.85)); F.quad(at(a1 + 0.1, h - 0.68, 1.33), at(a0 - 0.1, h - 0.68, 1.33), at(a0 - 0.1, h - 0.03, 0.02), at(a1 + 0.1, h - 0.03, 0.02), aw.map(v => v * 0.6)); } }
          else if (hasSh && r() < 0.93) { const sw = 0.5; for (const [x0, x1] of [[a0 - sw - 0.03, a0 - 0.03], [a1 + 0.03, a1 + sw + 0.03]]) { slab(F, x0, wy0, x1, wy1, 0, 0.06, sh); if (dt < 42) for (let k = 0; k < 7; k++) { const yy = wy0 + 0.14 + k * (wy1 - wy0 - 0.2) / 7; rect(Q, x0 + 0.06, yy, x1 - 0.06, yy + 0.09, 0.064, sh.map(v => v * 0.68)); } } } else if (!modern) { slab(F, a0 - 0.12, wy1, a1 + 0.12, wy1 + 0.14, 0, 0.1, trim); slab(F, a0 - 0.1, wy0 - 0.1, a1 + 0.1, wy0, 0, 0.12, trim); }
          if (!modern && f > 0 && !street && (id + i * 3 + f) % 3 === 0) { slab(F, a0 - 0.5, y + 0.36, a1 + 0.5, y + 0.52, 0, 0.75, trim); rect(A, a0 - 0.5, y + 0.52, a1 + 0.5, y + 1.42, 0.72, [40, 42, 46], [[0, 0], [(ww + 1) / 1.2, 0], [(ww + 1) / 1.2, 1], [0, 1]]); for (const sd of [a0 - 0.5, a1 + 0.5]) A.quad(at(sd, y + 0.52, 0), at(sd, y + 0.52, 0.72), at(sd, y + 1.42, 0.72), at(sd, y + 1.42, 0), [40, 42, 46], [[0, 0], [0.6, 0], [0.6, 1], [0, 1]]); } }
        if (modern && f > 0 && !under) { const s0 = off + 0.1, s1 = len - off - 0.1; slab(F, s0, y - 0.12, s1, y + 0.1, 0, 1.45, [226, 226, 222]); if (glassRail) { rect(L, s0, y + 0.1, s1, y + 1.05, 1.42, [96, 122, 128]); } else rect(A, s0, y + 0.1, s1, y + 1.08, 1.42, [214, 214, 212], [[0, 0], [(s1 - s0) / 1.2, 0], [(s1 - s0) / 1.2, 1], [0, 1]]); slab(F, s0, y + 1.05, s1, y + 1.11, 1.38, 1.46, [190, 192, 194]); for (let i = 0; i <= n; i += 2) { const s = clamp(off + i * bw, s0 + 0.08, s1 - 0.08); slab(F, s - 0.07, y + 0.1, s + 0.07, top - 0.12, 0, 1.4, col); } }
        else if (!modern && f > 0 && (f === 1 || id % 3 === 0)) slab(F, -0.05, y - 0.02, len + 0.05, y + 0.16, 0, 0.12, trim); }
      if (!modern) { slab(F, -0.3, y1 - 0.45, len + 0.3, y1 - 0.22, 0, 0.32, trim); slab(F, -0.5, y1 - 0.22, len + 0.5, y1 + 0.04, 0, 0.55, trim); } else slab(F, 0, y1 - 0.1, len, y1 + 0.12, 0, 0.3, [226, 226, 222]); }
    // roof: clay tiles sloping in from the edge, or a flat terrace with a parapet
    const N = P.length, ins = P.map((p, i) => { const a = P[(i + N - 1) % N], b = P[(i + 1) % N], l1 = Math.hypot(p[0] - a[0], p[1] - a[1]) || 1, l2 = Math.hypot(b[0] - p[0], b[1] - p[1]) || 1, n1 = [(p[1] - a[1]) / l1, -(p[0] - a[0]) / l1], n2 = [(b[1] - p[1]) / l2, -(b[0] - p[0]) / l2], k = Math.max(0.35, 1 + n1[0] * n2[0] + n1[1] * n2[1]), w = Math.min(3.2, Math.sqrt(B.A) * 0.2); return [p[0] - (n1[0] + n2[0]) / k * w, p[1] - (n1[1] + n2[1]) / k * w]; }); let A2 = 0; for (let i = 0; i < N; i++) A2 += ins[i][0] * ins[(i + 1) % N][1] - ins[(i + 1) % N][0] * ins[i][1]; A2 /= 2; const tiled = red && !modern && A2 > B.A * 0.18 && ins.every(p => pointInPoly(p[0], p[1], P));
    const cap = tiled ? ins : P, cy = tiled ? y1 + 1.35 : y1; { const m = tiled ? R : F, c = tiled ? [225, 215, 210] : rc.map(v => clamp(v * 0.8 + 8, 60, 176)), T = earcut2(cap), s0 = m.count; for (const p of cap) m._v(p[0], cy, p[1], 0, 1, 0, c, p[0] / 2.4, p[1] / 2.4); for (let i = 0; i < T.length; i += 3) m.i.push(s0 + T[i], s0 + T[i + 2], s0 + T[i + 1]); }
    for (let i = 0; i < N; i++) { const a = P[i], b = P[(i + 1) % N], l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, n = [(b[1] - a[1]) / l, -(b[0] - a[0]) / l]; if (tiled) { const c = ins[i], d = ins[(i + 1) % N], o = 0.6; R.quad([b[0] + n[0] * o, y1, b[1] + n[1] * o], [a[0] + n[0] * o, y1, a[1] + n[1] * o], [c[0], cy, c[1]], [d[0], cy, d[1]], [225, 215, 210], [[0, 0], [l / 2.4, 0], [l / 2.4, 1.5], [0, 1.5]]); } else { const pc2 = col.map(v => v * 0.95), t = 0.25, ia = [a[0] - n[0] * t, a[1] - n[1] * t], ib = [b[0] - n[0] * t, b[1] - n[1] * t]; F.quad([b[0], y1, b[1]], [a[0], y1, a[1]], [a[0], y1 + 1, a[1]], [b[0], y1 + 1, b[1]], pc2); F.quad([ia[0], y1, ia[1]], [ib[0], y1, ib[1]], [ib[0], y1 + 1, ib[1]], [ia[0], y1 + 1, ia[1]], pc2); F.quad([b[0], y1 + 1, b[1]], [a[0], y1 + 1, a[1]], [ia[0], y1 + 1, ia[1]], [ib[0], y1 + 1, ib[1]], trim); } }
    if (!tiled) { let X = 0, Zz = 0; for (const p of P) { X += p[0]; Zz += p[1]; } X /= N; Zz /= N; const k = Math.min(9, 1 + Math.floor(B.A / 90)); for (let i = 0; i < k; i++) { const p = P[Math.floor(r() * N)], t = r() * 0.7, x = X + (p[0] - X) * t, z = Zz + (p[1] - Zz) * t; if (!pointInPoly(x, z, P)) continue; const big = i === 0 && B.A > 140, s = big ? 3.4 : 0.8 + r() * 0.9, h = big ? 2.7 : 0.7 + r() * 0.6; F.box(x, y1 + h / 2, z, s, h, big ? 4 : s * 0.8, big ? col : [176, 178, 180], r() * 3); } } });
  const bars = canvasTex(app, 128, 96, (g, w, h) => { g.clearRect(0, 0, w, h); g.fillStyle = '#fff'; g.fillRect(0, 0, w, 7); g.fillRect(0, h - 9, w, 6); for (let x = 3; x < w; x += 12.8) g.fillRect(x, 0, 4, h); }, true);
  const rough = (o) => { const m = makeMaterial(o); m.useMetalness = true; return m; };
  const mw = this.skin(rough({ gloss: 0.22 }), dev, 'stucco', 0.7), mr = this.skin(rough({ gloss: 0.2 }), dev, 'roof', 1.2), mf = rough({ gloss: 0.3 }), ml = rough({ gloss: 0.94, metal: 0.1 }), ma = rough({ gloss: 0.5 }); ma.opacityMap = bars; ma.opacityMapChannel = 'a'; ma.alphaTest = 0.35; ma.alphaToCoverage = true; ma.update();
  for (const [n, m, t, uv] of [['walls', W, mw, 1], ['roofs', R, mr, 1], ['trim', F, mf, 0], ['fine', Q, rough({ gloss: 0.3 }), 0], ['glass', L, ml, 0], ['rails', A, ma, 1]]) if (m.count) { this.lin(m); if (n === 'walls' || n === 'trim' || n === 'roofs') { this.foot(m); this.grime(t, 'wall'); } if (n === 'glass') this.grime(t, 'glass'); const e = meshEntity(app, 'CB ' + n, m, t, { uv: !!uv, castShadows: n !== 'glass' && n !== 'fine' }); e.render.layers = n === 'rails' || n === 'fine' ? [pc.LAYERID_WORLD] : [pc.LAYERID_WORLD, this.layer.id]; root.addChild(e); }
  this.info += ', ' + this.near.length + ' rebuilt buildings, ' + nw + ' windows';
},
ground(game) {
  const td = game.td, app = game.app, dev = app.graphicsDevice, root = game.scene.root.findByName('CityBlocks'), hf = (x, z) => this.H(x, z), sy = this.seaY, S = new MB(), D = new MB(); S.noHF = D.noHF = true; this.banks(game, root); const uvp = p => [p[0] / 3, p[2] / 3];
  for (let s = 0; s < 2; s++) { const sg = s ? -1 : 1; for (let i = 0; i < td.N; i++) { const j = td.idx(i + 1), pit = k => !isNaN(td.pitLat[k]) && Math.sign(td.pitLat[k]) === sg ? Math.abs(td.pitLat[k]) + td.pitHalf + 1 : 0;
    const w0 = Math.max(td.wallOff[s][i], pit(i)) + 0.2, w1 = Math.max(td.wallOff[s][j], pit(j)) + 0.2, Q = (k, o, y) => { const p = td.pointAt(k, sg * o); return [p[0], y == null ? hf(p[0], p[1]) + 0.06 : y, p[1]]; };
    const put = (m, a, b, c, d, col) => { const X = (a[0] + b[0] + c[0] + d[0]) / 4, Y = (a[2] + b[2] + c[2] + d[2]) / 4; for (let q = -30; q <= 30; q++) { const c0 = td.c[td.idx(i + q)]; if (Math.hypot(c0[0] - X, c0[1] - Y) < td.hw - 0.4) return; } const V = sg > 0 ? [a, b, c, d] : [d, c, b, a]; let n = (V[1][2] - V[0][2]) * (V[2][0] - V[0][0]) - (V[1][0] - V[0][0]) * (V[2][2] - V[0][2]); const T = n > 0 ? V : [V[3], V[2], V[1], V[0]]; m.quad(T[0], T[1], T[2], T[3], col, T.map(uvp)); };
    for (let k = 0; k < 3; k++) { const o0 = td.hw - 0.05 + (w0 - td.hw + 0.05) * k / 3, o1 = td.hw - 0.05 + (w0 - td.hw + 0.05) * (k + 1) / 3, u0 = td.hw - 0.05 + (w1 - td.hw + 0.05) * k / 3, u1 = td.hw - 0.05 + (w1 - td.hw + 0.05) * (k + 1) / 3; put(D, Q(i, o0, td.h[i] + 0.012), Q(j, u0, td.h[j] + 0.012), Q(j, u1, td.h[j] + 0.012), Q(i, o1, td.h[i] + 0.012), [150, 150, 152]); }
} }
  const C = 2, Z = this.zone; const g2 = new SpatialGrid(25); for (let i = 0; i < td.N; i++) g2.add(td.c[i][0], td.c[i][1], i); const inside = (x, z) => { for (const j of g2.near(x, z)) { const c = td.c[j], n = td.n[j], la = (x - c[0]) * n[0] + (z - c[1]) * n[1], s = la > 0 ? 0 : 1; if ((x - c[0]) ** 2 + (z - c[1]) ** 2 < 900 && Math.abs((x - c[0]) * td.t[j][0] + (z - c[1]) * td.t[j][1]) < 2 && Math.abs(la) < Math.max(td.wallOff[s][j] + 1.6, !isNaN(td.pitLat[j]) && Math.sign(td.pitLat[j]) === (s ? -1 : 1) ? Math.abs(td.pitLat[j]) + td.pitHalf + 3 : 0)) return true; } return false; };
  const grn = new Set(); for (let i = 0; i < this.greens.length; i += 3) grn.add(Math.floor(this.greens[i] / C) + ',' + Math.floor(this.greens[i + 1] / C));
  const E = new MB(), r0 = mulberry32(5); E.noHF = true; for (let x = -700; x < 700; x += C) for (let z = -700; z < 700; z += C) { const k = this.zcell(x + 1, z + 1); if (k < 0 || Z[k] === 0) continue; const y = [hf(x, z), hf(x + C, z), hf(x + C, z + C), hf(x, z + C)]; if (Math.min(...y) < sy + 0.6) continue; { const mn = Math.min(...y), bi = Math.round((z + 700) / 2) * 700 + Math.round((x + 700) / 2); if (Math.max(...y) - mn > 1.3 && this.bank[bi]) for (let q = 0; q < 4; q++) y[q] = Math.min(y[q], mn + 0.7); } const steep = Math.max(...y) - Math.min(...y) > 1.0; if (steep && Z[k] === 1 && !inside(x + 1, z + 1) && r0() < (Math.max(...y) - Math.min(...y) > 1.7 ? 0.75 : 0.4)) this.greens.push(x + 0.4 + (x * 7.3 % 2 + 2) % 2, z + 0.4 + (z * 5.1 % 2 + 2) % 2, 2); const soil = steep || grn.has(Math.floor((x + 1) / C) + ',' + Math.floor((z + 1) / C)); const v = [[x, y[3] + 0.02, z + C], [x + C, y[2] + 0.02, z + C], [x + C, y[1] + 0.02, z], [x, y[0] + 0.02, z]]; const wall = Math.max(...y) - Math.min(...y) > 1.7, qx = Math.abs(hf(x + 7, z + 1) - hf(x - 5, z + 1)), qz = Math.abs(hf(x + 1, z + 7) - hf(x + 1, z - 5)), R3 = wall ? 6 : 3, M = soil && !wall ? E : S, b0 = M.count, col = wall ? [172, 162, 146] : soil ? [186, 196, 150] : [190, 187, 181]; for (const p of v) { const gx = (hf(p[0] + R3, p[2]) - hf(p[0] - R3, p[2])) / 2 / R3, gz = (hf(p[0], p[2] + R3) - hf(p[0], p[2] - R3)) / 2 / R3, l = Math.hypot(gx, 1, gz); M._v(p[0], p[1], p[2], -gx / l, 1 / l, -gz / l, col, wall ? (qx > qz ? p[2] : p[0]) / 3 : p[0] / 3, wall ? p[1] / 3 : p[2] / 3); } M.i.push(b0, b0 + 1, b0 + 2, b0, b0 + 2, b0 + 3); }
  const mp = this.skin(makeMaterial({ gloss: 0.3 }), dev, 'paving', 0.9); mp.diffuse = new pc.Color(1.34, 1.29, 1.22); this.grime(mp, 'ground'); const md = this.skin(makeMaterial({ gloss: 0.3 }), dev, 'asphalt', 0.9); md.diffuse = new pc.Color(1.9, 1.84, 1.74); this.grime(md, 'road');
  for (const [n, m, t] of [['paving', S, mp], ['apron', D, md], ['soil', E, this.grime(this.skin(makeMaterial({ gloss: 0.1 }), dev, 'grass', 0.8), 'ground')]]) if (m.count) root.addChild(meshEntity(app, 'CB ' + n, this.lin(m), t, { uv: true }));
  const sg = game.scene.root.findByName('Sidewalks'); if (sg) sg.enabled = false;
  { const e = game.scene.root.findByName('Satellite Ground'); if (e && e.render) { const m = e.render.meshInstances[0].mesh, V = []; m.getPositions(V); for (let i = 0; i < V.length; i += 3) { const k = this.zcell(V[i], V[i + 2]); if (k >= 0 && Z[k] !== 0) V[i + 1] = Math.min(V[i + 1] - 0.7, hf(V[i], V[i + 2]), hf(V[i] + 4, V[i + 2]), hf(V[i] - 4, V[i + 2]), hf(V[i], V[i + 2] + 4), hf(V[i], V[i + 2] - 4)) - 0.4; } m.setPositions(V); m.update(); } }
  // trees: along the pavements, and wherever the scan had greenery
  const leaf = canvasTex(app, 1024, 512, (g, w, h) => { const r = mulberry32(9); g.clearRect(0, 0, w, h); for (let i = 0; i < 520; i++) { const a = r() * 6.283, d = Math.pow(r(), 0.6) * 215, x = 256 + Math.cos(a) * d, y = 256 + Math.sin(a) * d, l = 13 + r() * 17, t = 0.55 + r() * 0.6; g.save(); g.translate(x, y); g.rotate(r() * 6.283); g.fillStyle = 'rgb(' + [84 * t, 104 * t, 52 * t].map(Math.round) + ')'; g.beginPath(); g.ellipse(0, 0, l, l * 0.42, 0, 0, 7); g.fill(); g.restore(); }
    g.strokeStyle = 'rgb(96,104,52)'; g.lineWidth = 7; g.beginPath(); g.moveTo(768, 508); g.lineTo(768, 6); g.stroke(); for (let y = 12; y < 480; y += 9) { const L = 215 * Math.sin(Math.PI * Math.min(1, 0.12 + (y / 480) * 0.86)); for (const s of [-1, 1]) { const t = 0.6 + r() * 0.55; g.strokeStyle = 'rgb(' + [88 * t, 116 * t, 52 * t].map(Math.round) + ')'; g.lineWidth = 9; g.beginPath(); g.moveTo(768, y + 22); g.quadraticCurveTo(768 + s * L * 0.6, y + 14, 768 + s * L, y - 16 + r() * 34); g.stroke(); } } }, false);
  const TL = new MB(), TB = new MB(); TL.noHF = TB.noHF = true; const r = mulberry32(77);
  const card = (c, n, s, col, cx, cy, cz) => { const u = Math.abs(n[1]) > 0.9 ? [1, 0, 0] : [n[2], 0, -n[0]], l = Math.hypot(...u); u[0] /= l; u[2] /= l; const v = [n[1] * u[2] - n[2] * u[1], n[2] * u[0] - n[0] * u[2], n[0] * u[1] - n[1] * u[0]], a = r() * 6.28, ca = Math.cos(a) * s, sa = Math.sin(a) * s, p = [], b = TL.count; for (const [x, y, uu, vv] of [[-1, -1, 0, 1], [1, -1, 0.5, 1], [1, 1, 0.5, 0], [-1, 1, 0, 0]]) { const X = x * ca - y * sa, Y = x * sa + y * ca, q = [c[0] + u[0] * X + v[0] * Y, c[1] + u[1] * X + v[1] * Y, c[2] + u[2] * X + v[2] * Y], m = [q[0] - cx, (q[1] - cy) + 0.4, q[2] - cz], ml = Math.hypot(...m) || 1; TL._v(q[0], q[1], q[2], m[0] / ml, m[1] / ml, m[2] / ml, col, uu, vv); } TL.i.push(b, b + 1, b + 2, b, b + 2, b + 3); };
  const crown = (x, y, z, rx, ry, n, s, t) => { for (let i = 0; i < n; i++) { const a = r() * 6.283, e = Math.asin(r() * 1.7 - 0.7), d = 0.72 + r() * 0.3, nx = Math.cos(e) * Math.cos(a), ny = Math.sin(e), nz = Math.cos(e) * Math.sin(a), k = 0.62 + 0.38 * (ny * 0.5 + 0.5) + (r() - 0.5) * 0.2, jx = nx + (r() - 0.5) * 0.9, jy = ny + (r() - 0.5) * 0.9, jz = nz + (r() - 0.5) * 0.9, jl = Math.hypot(jx, jy, jz) || 1; card([x + nx * rx * d, y + ny * ry * d, z + nz * rx * d], [jx / jl, jy / jl, jz / jl], s * (0.8 + r() * 0.4), t.map(v => Math.min(255, v * k)), x, y - ry * 0.4, z); } };
  const tree = (x, z, kind, h) => { const y = hf(x, z), br = [84, 68, 54]; if (kind === 'palm') { const tx = x + (r() - 0.5) * 0.8, tz = z + (r() - 0.5) * 0.8, ty = y + h; TB.tube([x, y - 0.3, z], [tx, ty, tz], 0.24, [98, 84, 66], 8, 0.17); for (let f = 0; f < 17; f++) { const a = f / 17 * 6.283 + r() * 0.3, up = f % 3 === 0 ? 1.1 : f % 3 === 1 ? 0.45 : -0.2, L = 2.9 + r() * 0.8, W2 = 0.75, S2 = 4; let q = [tx, ty, tz], pr = null; const c = [215, 215, 200].map(v => v * (0.75 + r() * 0.3)); for (let k = 0; k <= S2; k++) { const t = k / S2, R2 = L * t, yy = ty + up * t * 1.6 - 2.5 * t * t, px2 = tx + Math.cos(a) * R2, pz = tz + Math.sin(a) * R2, sx = -Math.sin(a) * W2, sz = Math.cos(a) * W2, cur = [[px2 - sx, yy - 0.12, pz - sz], [px2 + sx, yy - 0.12, pz + sz], 1 - t]; if (pr) { const b = TL.count; for (const [v, u] of [[pr[0], 0.5], [pr[1], 1], [cur[1], 1], [cur[0], 0.5]]) TL._v(v[0], v[1], v[2], Math.cos(a) * 0.4, 0.9, Math.sin(a) * 0.4, c, u, v === pr[0] || v === pr[1] ? pr[2] : cur[2]); TL.i.push(b, b + 1, b + 2, b, b + 2, b + 3); } pr = cur; } } }
    else if (kind === 'pine') { TB.tube([x, y - 0.3, z], [x + 0.4, y + h * 0.8, z + 0.3], 0.26, br, 8, 0.16); for (let k = 0; k < 4; k++) { const a = k * 1.57 + r(); TB.tube([x + 0.3, y + h * 0.6, z + 0.2], [x + Math.cos(a) * 2, y + h * 0.88, z + Math.sin(a) * 2], 0.1, br, 5, 0.05); } crown(x + 0.4, y + h * 0.92, z + 0.3, h * 0.36, h * 0.11, 62, 1.0, [196, 220, 170]); }
    else if (kind === 'bush') crown(x, y + h * 0.35, z, h * 0.6, h * 0.5, 16, h * 0.34, [205, 225, 175]); else { TB.tube([x, y - 0.3, z], [x, y + h * 0.5, z], 0.2, br, 8, 0.14); const T = [196, 208, 160].map(v => v * (0.85 + r() * 0.25)); crown(x, y + h * 0.7, z, h * 0.24, h * 0.27, 34, 1.15, T); for (let k = 0; k < 4; k++) { const a = k * 1.57 + r() * 1.2, d = h * (0.13 + r() * 0.08); crown(x + Math.cos(a) * d, y + h * (0.54 + r() * 0.2), z + Math.sin(a) * d, h * 0.17, h * 0.15, 15, 1.0, T.map(v => v * (0.9 + r() * 0.2))); } } };
  const free = (x, z, m) => { for (const [a, b] of [[0, 0], [m, 0], [-m, 0], [0, m], [0, -m]]) { const k = this.zcell(x + a, z + b); if (k < 0 || Z[k] !== 1) return false; } for (let j = 0; j < td.N; j++) { const c = td.c[j], q = Math.max(td.hw + 2, Math.min(td.wallOff[0][j], td.wallOff[1][j]) + 0.8); const e2 = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (e2 < q * q) return false; if (e2 < 3000 && !isNaN(td.pitLat[j])) { const n = td.n[j], t = td.t[j]; if (Math.abs((x - c[0]) * t[0] + (z - c[1]) * t[1]) < 3) { const la = ((x - c[0]) * n[0] + (z - c[1]) * n[1]) * Math.sign(td.pitLat[j]); if (la > 0 && la < Math.abs(td.pitLat[j]) + td.pitHalf + 21) return false; } } } return hf(x, z) > sy + 1.5; }; let nt = 0;
  const planted = this.planted = []; for (let s = 0; s < 2; s++) for (let i = 0; i < td.N; i += Math.round(11 / td.ds)) { if (r() < 0.3) continue; const w = td.wallOff[s][i] + 3.6, p = td.pointAt(i, (s ? -1 : 1) * w); if (!isNaN(td.pitLat[i]) && Math.sign(td.pitLat[i]) === (s ? -1 : 1)) continue; if (!free(p[0], p[1], 2.4) || !trackClear(td, p[0], p[1], i, 3) || occAt(td, p[0], p[1]) || (td.realStandPolys || []).some(Q => pointInPoly(p[0], p[1], Q))) continue; tree(p[0], p[1], Math.floor(i / 130) % 3 === 0 ? 'round' : 'palm', Math.floor(i / 130) % 3 === 0 ? 7 + r() * 2 : 7.5 + r() * 3); nt++; planted.push(p); }
  const used = new Set(); for (let i = 0; i < this.greens.length; i += 3) { const x = this.greens[i], z = this.greens[i + 1], h = this.greens[i + 2], cs = h <= 2 ? 2.7 : 5.5, k = Math.floor(x / cs) + ',' + Math.floor(z / cs); if (used.has(k) || inside(x, z) || !free(x, z, 1.5)) continue; used.add(k); tree(x, z, h > 7 ? (r() < 0.45 ? 'pine' : 'round') : h > 4 ? 'round' : 'bush', h > 4 ? clamp(h, 5, 13) : 2 + r() * 1.4); nt++; }
  { let arc = 0, L = null; for (const q of this.strips) { if (L && Math.hypot(q.x - L.x, q.z - L.z) > 9) arc += 40; else if (L) arc += Math.hypot(q.x - L.x, q.z - L.z); L = q; const tall = q.top - q.g, v = Math.sin(arc * 0.21) + Math.sin(arc * 0.083 + 1.3) + Math.sin(arc * 0.57) * 0.4; // ivy spilling over the top in patches
    if (v > -0.55 && tall > 2.6) { const h = Math.min(tall * 0.95, (1.3 + v * 1.0 + r() * 0.9) * 1.5); for (let k = 0; k * 0.8 < h; k++) crown(q.x + q.nx * (0.55 + r() * 0.25), q.top - 0.75 - k * 0.8, q.z + q.nz * (0.55 + r() * 0.25), 0.85 * (1 - k * 0.8 / h * 0.45), 0.6, 9, 0.5, [150, 182, 120]); }
    if (r() < 0.8) { const b = 0.9 + r() * 1.3, o = 0.7 + r() * 1.1, x = q.x + q.nx * o, z = q.z + q.nz * o; if (!inside(x, z)) crown(x, hf(x, z) + b * 0.4, z, b * 0.75, b * 0.55, 15, b * 0.4, r() < 0.15 ? [255, 150, 190] : [205, 225, 175]); } } }
  this.props(game, root, free, tree);
  const mt = makeMaterial({ map: leaf, gloss: 0.12 }); mt.opacityMap = leaf; mt.opacityMapChannel = 'a'; mt.alphaTest = 0.4; mt.alphaToCoverage = true; mt.twoSidedLighting = false; mt.update();
  if (TL.count) root.addChild(meshEntity(app, 'CB leaves', TL, mt, { uv: true, castShadows: true })); if (TB.count) root.addChild(meshEntity(app, 'CB trunks', this.lin(TB), makeMaterial({ gloss: 0.15 }), { castShadows: true })); this.info += ', ' + nt + ' trees';
},
tidy(game) {
  const td = game.td, root = game.scene.root, g = new SpatialGrid(30); for (let i = 0; i < td.N; i++) g.add(td.c[i][0], td.c[i][1], i); const hN = (x, z, yy) => { let b = 1e9, h = null; for (const j of g.near(x, z)) { const c = td.c[j], d = (c[0] - x) ** 2 + (c[1] - z) ** 2; if (d < 400 && Math.abs(yy - td.h[j]) < 5) return null; if (d < b) { b = d; h = td.h[j]; } } return h; };
  for (const nm of ['Markings', 'Barriers', 'Barrier Faces', 'Armco', 'Sponsors']) { const e = root.findByName(nm); if (!e || !e.render) continue; const m = e.render.meshInstances[0].mesh, V = []; m.getPositions(V); let n = 0; for (let q = 0; q + 11 < V.length; q += 12) { const y = Math.min(V[q + 1], V[q + 4], V[q + 7], V[q + 10]), h = hN(V[q], V[q + 2], y); if (h == null || h > -3 || y < h + 4.5 || y > 5 || y < -1.5) continue; for (let k = 1; k < 12; k += 3) V[q + k] += h; n++; } if (n) { m.setPositions(V); m.update(); } }
  let top = 7; const own = (x, y, z) => { let any = false; for (const j of g.near(x, z)) { const c = td.c[j], d = Math.hypot(c[0] - x, c[1] - z); if (d > 45) continue; any = true; if (d < Math.max(td.wallOff[0][j], td.wallOff[1][j], isNaN(td.pitLat[j]) ? 0 : Math.abs(td.pitLat[j]) + td.pitHalf + 3) + 2.5 && y > td.h[j] - 1.2 && y < td.h[j] + top) return true; } return !any; };
  for (const nm of ['Barriers', 'Barrier Faces', 'Armco', 'CatchFence', 'Sponsors']) for (const e of root.find(x => x.name === nm && x.render)) { top = nm === 'CatchFence' ? 6 : 1.9; const m = e.render.meshInstances[0].mesh, V = []; m.getPositions(V); let n = 0; for (let q = 0; q + 11 < V.length; q += 12) { let bad = 0; for (let k = 0; k < 12; k += 3) if (!own(V[q + k], V[q + k + 1], V[q + k + 2])) bad++; if (bad < 1) continue; for (let k = 3; k < 12; k++) V[q + k] = V[q + k % 3]; n++; } if (n) { m.setPositions(V); m.update(); } this.info += ', -' + n + ' ' + nm; }
  for (const e of root.find(x => x.name === 'People' && x.render)) { const m = e.render.meshInstances[0].mesh, V = [], bad = [], at = new Set(); m.getPositions(V); for (let q = 0; q < V.length; q += 3) { const x = V[q], y = V[q + 1], z = V[q + 2], k = Math.round(x * 2) + ',' + Math.round(z * 2); if (at.has(k)) continue; at.add(k); for (const j of g.near(x, z)) { const c = td.c[j]; if (Math.hypot(c[0] - x, c[1] - z) < Math.min(td.wallOff[0][j], td.wallOff[1][j]) - 0.3 && y > td.h[j] - 2 && y < td.h[j] + 6) { bad.push([x, z]); break; } } }
    if (bad.length) { const gb = new SpatialGrid(4); bad.forEach((b, i) => gb.add(b[0], b[1], i)); for (let q = 0; q < V.length; q += 3) for (const i of gb.near(V[q], V[q + 2])) if (Math.hypot(V[q] - bad[i][0], V[q + 2] - bad[i][1]) < 3.6) { V[q + 1] = -300; break; } m.setPositions(V); m.update(); } }
  for (const e of root.find(x => x.name === 'Crowd' && x.render)) { const m = e.render.meshInstances[0].material; m.diffuse = new pc.Color(0.42, 0.41, 0.4); m.update(); }
  for (const e of root.find(x => x.name === 'Real Tunnels' && x.render)) { const m = e.render.meshInstances[0].material; m.diffuse = new pc.Color(0.42, 0.4, 0.37); m.gloss = 0.35; m.update(); }
  const e = root.findByName('Buildings'); if (!e || !e.render) return; const mi = e.render.meshInstances[0], P = [], N = [], C = [], I = []; mi.mesh.getPositions(P); mi.mesh.getNormals(N); mi.mesh.getColors(C); mi.mesh.getIndices(I); let mx = 0; for (let i = 0; i < Math.min(400, C.length); i++) mx = Math.max(mx, C[i]); const f = mx <= 1.01 ? 255 : 1, is = (v, r, g2, b) => Math.abs(C[v * 4] * f - r) < 2 && Math.abs(C[v * 4 + 1] * f - g2) < 2 && Math.abs(C[v * 4 + 2] * f - b) < 2, K = [];
  for (let q = 0; q < I.length; q += 3) { const v = I[q]; if (is(v, 60, 64, 70) || is(v, 235, 236, 240) || is(v, 235, 235, 240) || is(v, 226, 98, 43) || is(v, 90, 94, 100)) continue; { const x = (P[v * 3] + P[I[q + 1] * 3] + P[I[q + 2] * 3]) / 3, y = P[v * 3 + 1], z = (P[v * 3 + 2] + P[I[q + 1] * 3 + 2] + P[I[q + 2] * 3 + 2]) / 3; let on = false; for (const j of g.near(x, z)) { const c = td.c[j]; if (Math.hypot(c[0] - x, c[1] - z) < Math.min(td.wallOff[0][j], td.wallOff[1][j]) + 0.4 && y > td.h[j] - 2 && y < td.h[j] + 5) { on = true; break; } } if (on) continue; } K.push(I[q], I[q + 1], I[q + 2]); }
  const X = new MB(); X.noHF = true; for (let v = 0; v + 3 < P.length / 3; v += 4) { if (!is(v, 225, 228, 232) || Math.abs(N[v * 3 + 1]) > 0.3) continue; const n = [N[v * 3], N[v * 3 + 2]], y0 = Math.min(P[v * 3 + 1], P[v * 3 + 4], P[v * 3 + 7], P[v * 3 + 10]); let A = [P[v * 3], y0, P[v * 3 + 2]], B = A; for (const k of [3, 6, 9]) if (Math.hypot(P[v * 3 + k] - A[0], P[v * 3 + k + 2] - A[2]) > 0.5) { B = [P[v * 3 + k], y0, P[v * 3 + k + 2]]; break; } if (-(B[2] - A[2]) * n[0] + (B[0] - A[0]) * n[1] < 0) [A, B] = [B, A]; const l = Math.hypot(B[0] - A[0], B[2] - A[2]); if (l > 9 || l < 1) continue; for (const sd of [1, -1]) { if (sd < 0) { [A, B] = [B, A]; n[0] *= -1; n[1] *= -1; } const Q = (t, y, o) => [A[0] + (B[0] - A[0]) * t + n[0] * o, A[1] + y, A[2] + (B[2] - A[2]) * t + n[1] * o]; for (const [a, b] of [[0.8, 2.7], [3.9, 5.8]]) for (const [s, e2] of [[0.08, 0.46], [0.54, 0.92]]) X.quad(Q(s, a, 0.04), Q(e2, a, 0.04), Q(e2, b, 0.04), Q(s, b, 0.04), [30, 38, 48]); X.quad(Q(0, 6.7, 0.35), Q(1, 6.7, 0.35), Q(1, 7.1, 0.35), Q(0, 7.1, 0.35), [214, 208, 196]); } }
  for (let v = 0; v < P.length / 3; v++) if (is(v, 225, 228, 232)) { C[v * 4] = 168 / f; C[v * 4 + 1] = 152 / f; C[v * 4 + 2] = 126 / f; }
  if (X.count) root.addChild(meshEntity(game.app, 'CB pit windows', this.lin(X), makeMaterial({ gloss: 0.8, metal: 0.2 })));
  const M = new pc.Mesh(game.app.graphicsDevice); M.setPositions(P); M.setNormals(N); M.setColors32(new Uint8Array(C.map(v => Math.round(v * f)))); M.setIndices(P.length / 3 > 65535 ? new Uint32Array(K) : new Uint16Array(K)); M.update(pc.PRIMITIVE_TRIANGLES); mi.mesh = M;
},
grime(m, kind) {
  if (!m || m._grime) return m; m._grime = kind; const base = pc.ShaderChunks.get(pc.Application.getApplication().graphicsDevice, pc.SHADERLANGUAGE_GLSL).get('diffusePS');
  const fn = `
float cH(vec2 p) { p = fract(p * vec2(0.1031, 0.1030)); p += dot(p, p.yx + 33.33); return fract((p.x + p.y) * p.x * 7.13); }
float cN(vec2 p) { vec2 i = floor(p), f = fract(p); f = f * f * (3.0 - 2.0 * f); return mix(mix(cH(i), cH(i + vec2(1.0, 0.0)), f.x), mix(cH(i + vec2(0.0, 1.0)), cH(i + vec2(1.0, 1.0)), f.x), f.y); }
`, wallUv = `vec3 gn = dVertexNormalW; vec2 gt = normalize(vec2(-gn.z, gn.x) + vec2(1e-4, 0.0)); vec2 gq = vec2(dot(vPositionW.xz, gt), vPositionW.y);`;
  const body = {
    wall: `${wallUv}
	float hg = vVertexColor.a * 12.0;
	if (abs(gn.y) < 0.6) { float a = cN(gq * 0.11 + 3.0) * 0.6 + cN(gq * vec2(0.55, 0.4)) * 0.4, s = cN(vec2(gq.x * 2.1, gq.y * 0.11)) * 0.62 + cN(vec2(gq.x * 7.3, gq.y * 0.23)) * 0.38; dAlbedo *= mix(0.84, 1.07, a); dAlbedo = mix(dAlbedo, dAlbedo * vec3(0.60, 0.54, 0.47), smoothstep(0.52, 0.9, s) * 0.5); dAlbedo *= mix(vec3(0.50, 0.47, 0.44), vec3(1.0), smoothstep(-0.1, 1.2 + a * 1.8, hg)); }
	else { float a = cN(vPositionW.xz * 0.22), b = cN(vPositionW.xz * 1.3); dAlbedo *= mix(0.62, 1.05, a * 0.65 + b * 0.35); }`,
    ground: `vec2 g = vPositionW.xz; float a = cN(g * 0.13), b = cN(g * 0.9 + 7.0), c = cN(g * 5.3); dAlbedo *= mix(0.66, 1.1, a) * mix(0.86, 1.07, b) * mix(0.94, 1.04, c); dAlbedo *= 1.0 - 0.32 * smoothstep(0.7, 0.92, cN(g * 0.5 + 19.0));`,
    road: `vec2 g = vPositionW.xz; float a = cN(g * 0.07), b = cN(g * 0.6 + 7.0); dAlbedo *= mix(0.80, 1.12, a) * mix(0.92, 1.06, b);`,
    scan: `float ex = max(0.0, dAlbedo.b - max(dAlbedo.r, dAlbedo.g) * 0.96); dAlbedo.b -= ex * 0.8; dAlbedo.rg += ex * vec2(0.18, 0.22); dAlbedo = pow(max(dAlbedo, vec3(0.0)), vec3(0.9));`,
    car: `float mx = max(dAlbedo.r, max(dAlbedo.g, dAlbedo.b)), mn = min(dAlbedo.r, min(dAlbedo.g, dAlbedo.b)); if (mx - mn < 0.05 && mx < 0.34) dAlbedo *= 0.25;`,
    paint: `vec2 g = vPositionW.xz; float l = dot(dAlbedo, vec3(0.3, 0.59, 0.11)), a = cN(g * 1.1), b = cN(g * 7.0), c = cN(g * 0.23 + 5.0); dAlbedo = mix(vec3(l), dAlbedo, 0.86) * mix(0.50, 0.92, smoothstep(0.1, 0.75, a * 0.5 + b * 0.25 + c * 0.35));`,
    barrier: `${wallUv} float l = dot(dAlbedo, vec3(0.3, 0.59, 0.11)); float a = cN(gq * vec2(0.6, 2.1)), b = cN(gq * vec2(5.0, 0.9)), c = cN(gq * 11.0); dAlbedo = mix(vec3(l), dAlbedo, 0.88) * mix(0.50, 0.88, clamp(a * 0.55 + b * 0.35 + c * 0.2, 0.0, 1.0));`,
    glass: `${wallUv}
	float vl = dot(dAlbedo, vec3(0.34));
	if (abs(gn.y) < 0.5) {
		if (vl < 0.075) { // an imagined room behind every window, with depth
			vec3 d = -dViewDirW; vec2 S = vec2(3.4, 3.1); vec3 r = vec3(dot(d.xz, gt), d.y, max(0.06, -dot(d, gn))); vec2 id = floor(gq / S), f = gq - id * S; float D = 3.2 + cH(id + 3.0) * 2.0;
			float tx = (r.x > 0.0 ? S.x - f.x : -f.x) / (abs(r.x) < 1e-3 ? 1e-3 : r.x), ty = (r.y > 0.0 ? S.y - f.y : -f.y) / (abs(r.y) < 1e-3 ? 1e-3 : r.y), tz = D / r.z, t = min(min(tx, ty), tz); vec3 h = vec3(f, 0.0) + r * t; float q = cH(id + 11.0);
			vec3 w = mix(vec3(0.42, 0.36, 0.29), vec3(0.30, 0.33, 0.36), q), c = w * 0.75; if (t == ty) c = r.y > 0.0 ? vec3(0.55, 0.53, 0.50) : vec3(0.17, 0.11, 0.07); else if (t == tz) { c = w; float px = step(abs(h.x - S.x * (0.3 + q * 0.4)), 0.42) * step(abs(h.y - 1.55), 0.32); c = mix(c, vec3(0.10 + q * 0.2, 0.12, 0.16), px); c = mix(c, vec3(0.09, 0.07, 0.06), step(h.y, 0.75) * step(abs(h.x - S.x * 0.5), 1.0)); }
			dAlbedo = c * (0.34 - 0.24 * clamp(h.z / D, 0.0, 1.0)); if (cH(id + 29.0) > 0.9) dAlbedo += c * vec3(0.55, 0.40, 0.22);
		} else if (dAlbedo.r > dAlbedo.b * 1.05) dAlbedo *= 0.62 + 0.3 * sin(gq.x * 19.0) * sin(gq.x * 7.0 + 2.0) + 0.1; // curtains
	}`
  }[kind];
  const i = base.lastIndexOf('}'), src = fn + base.slice(0, i) + '\n' + body + '\n}\n'; m.getShaderChunks(pc.SHADERLANGUAGE_GLSL).set('diffusePS', src); m.update(); return m;
},
foot(mb) { for (let i = 0; i < mb.p.length; i += 3) mb.c[i / 3 * 4 + 3] = clamp((mb.p[i + 1] - this.H(mb.p[i], mb.p[i + 2])) / 12, 0, 1) * 255; return mb; },
chunks(e, size, far, wide) {
  if (!e || !e.render) return 0; const cut = v => wide && Math.abs(v) > 700 ? Math.floor(v / wide) * 7 + (v > 0 ? 900 : -900) : Math.floor(v / size); const out = []; for (const mi of e.render.meshInstances) { const m = mi.mesh, P = [], N = [], C = [], U = [], I = []; m.getPositions(P); m.getNormals(N); m.getColors(C); m.getUvs(0, U); m.getIndices(I); if (I.length < 6000) { out.push(new pc.MeshInstance(m, mi.material)); continue; }
    const f = C.length && Math.max(...C.slice(0, 4000)) <= 1.01 ? 255 : 1, cells = new Map(); for (let q = 0; q < I.length; q += 3) { const a = I[q] * 3, b = I[q + 1] * 3, c = I[q + 2] * 3, k = cut((P[a] + P[b] + P[c]) / 3) * 4096 + cut((P[a + 2] + P[b + 2] + P[c + 2]) / 3); let L = cells.get(k); if (!L) cells.set(k, L = []); L.push(I[q], I[q + 1], I[q + 2]); }
    const map = new Int32Array(P.length / 3); for (const L of cells.values()) { map.fill(-1); const p = [], n = [], c = [], u = [], ix = new Uint32Array(L.length); let v = 0; for (let q = 0; q < L.length; q++) { const s = L[q]; if (map[s] < 0) { map[s] = v++; p.push(P[s * 3], P[s * 3 + 1], P[s * 3 + 2]); if (N.length) n.push(N[s * 3], N[s * 3 + 1], N[s * 3 + 2]); if (C.length) c.push(C[s * 4] * f, C[s * 4 + 1] * f, C[s * 4 + 2] * f, C[s * 4 + 3] * f); if (U.length) u.push(U[s * 2], U[s * 2 + 1]); } ix[q] = map[s]; }
      const M = new pc.Mesh(m.device || pc.Application.getApplication().graphicsDevice); M.setPositions(p); if (n.length) M.setNormals(n); if (c.length) M.setColors32(new Uint8ClampedArray(c)); if (u.length) M.setUvs(0, u); M.setIndices(ix); M.update(pc.PRIMITIVE_TRIANGLES); const I2 = new pc.MeshInstance(M, mi.material); out.push(I2); if (far) { const b = M.aabb.center; this.lod.push([I2, b.x, b.z, far + size * 0.6]); } } }
  const r = e.render, cs = r.castShadows, rs = r.receiveShadows, ly = r.layers.slice(); r.meshInstances = out; r.castShadows = cs; r.receiveShadows = rs; r.layers = ly; if (wide) for (const q of out) if (Math.hypot(q.aabb.center.x, q.aabb.center.z) > 900) q.castShadow = false; return out.length;
},
banks(game, root) {
  const td = game.td, W = new MB(), K = new MB(), N = td.N; W.noHF = K.noHF = true; this.strips = []; const G = new SpatialGrid(30); for (let i = 0; i < N; i++) G.add(td.c[i][0], td.c[i][1], i);
  for (let s = 0; s < 2; s++) { const sg = s ? -1 : 1; let arc = 0; const at = i => { const w = td.wallOff[s][i] + 0.55, p = td.pointAt(i, sg * w); let g = 1e9; for (const q of G.near(p[0], p[1])) { if (Math.min(Math.abs(q - i), N - Math.abs(q - i)) < 40 || td.h[q] > td.h[i] - 2) continue; const c = td.c[q], dx = p[0] - c[0], dz = p[1] - c[1], d = Math.hypot(dx, dz) || 1, n = td.n[q], need = td.wallOff[dx * n[0] + dz * n[1] > 0 ? 0 : 1][q] + 1.1; if (d < need) { p[0] = c[0] + dx / d * need; p[1] = c[1] + dz / d * need; } } for (const o of [1.6, 3, 4.5]) { const q = td.pointAt(i, sg * (w + o)); g = Math.min(g, this.H(q[0], q[1])); } const low = Math.hypot(p[0] - td.c[i][0], p[1] - td.c[i][1]) < td.wallOff[s][i] + 0.35; return { p, low, top: td.h[i] + (low ? -0.3 : 0.12), g, d: td.h[i] - g }; };
    const fold = new Uint8Array(N); for (let i = 0; i < N; i++) if (Math.abs(td.k[i]) > 1 / 9) { const p = td.pointAt(i, sg * 6), a = td.c[td.idx(i - 8)], b = td.c[td.idx(i + 8)], o = td.pointAt(i, -sg * 6), f = v => Math.hypot(v[0] - a[0], v[1] - a[1]) + Math.hypot(v[0] - b[0], v[1] - b[1]); if (f(p) < f(o)) for (let q = -14; q <= 14; q++) fold[td.idx(i + q)] = 1; }
    let A = at(0); for (let i = 0; i < N; i++) { const j = td.idx(i + 1), B = at(j), l = Math.hypot(B.p[0] - A.p[0], B.p[1] - A.p[1]); if (!fold[i] && Math.max(A.d, B.d) > 1.1 && l < 6 && !(td.crossHigh && td.crossHigh[i]) && !(i > 294 && i < 498)) { const a = [A.p[0], A.g - 1.6, A.p[1]], b = [B.p[0], B.g - 1.6, B.p[1]], c = [B.p[0], B.top, B.p[1]], d = [A.p[0], A.top, A.p[1]], Z = 4.6, u0 = arc / Z, u1 = (arc + l) / Z, uv = [[u0, a[1] / Z], [u1, b[1] / Z], [u1, c[1] / Z], [u0, d[1] / Z]]; if (sg > 0) W.quad(b, a, d, c, [205, 198, 186], [uv[1], uv[0], uv[3], uv[2]]); else W.quad(a, b, c, d, [205, 198, 186], uv);
        if (A.low || B.low) { arc += l; A = B; continue; } const n0 = td.n[i], n1 = td.n[j], o = sg * 0.28, k = [[A.p[0] + n0[0] * o, A.top + 0.02, A.p[1] + n0[1] * o], [B.p[0] + n1[0] * o, B.top + 0.02, B.p[1] + n1[1] * o]], z = [[A.p[0] - n0[0] * o, A.top + 0.02, A.p[1] - n0[1] * o], [B.p[0] - n1[0] * o, B.top + 0.02, B.p[1] - n1[1] * o]]; K.quad(z[0], z[1], k[1], k[0], [196, 190, 178]); K.quad([k[0][0], k[0][1] - 0.3, k[0][2]], [k[1][0], k[1][1] - 0.3, k[1][2]], k[1], k[0], [188, 182, 170]);
        this.strips.push({ i, sg, x: A.p[0] + n0[0] * sg * 0.3, z: A.p[1] + n0[1] * sg * 0.3, top: A.top, g: A.g, d: A.d, nx: n0[0] * sg, nz: n0[1] * sg }); }
      arc += l; A = B; } }
  if (W.count) { const m = this.skin(makeMaterial({ gloss: 0.25 }), game.app.graphicsDevice, 'stonewall', 0.8); m.diffuse = new pc.Color(0.98, 0.95, 0.92); this.grime(m, 'wall'); root.addChild(meshEntity(game.app, 'CB stone', this.foot(this.lin(W)), m, { uv: true, castShadows: true })); root.addChild(meshEntity(game.app, 'CB coping', this.lin(K), this.grime(makeMaterial({ gloss: 0.25 }), 'ground'), { castShadows: true })); }
},
props(game, root, free, tree) {
  const td = game.td, app = game.app, r = mulberry32(4242), hf = (x, z) => this.H(x, z), M = new MB(), C = new MB(); M.noHF = C.noHF = true; const N = td.N, st = m => Math.max(1, Math.round(m / td.ds)); let nc = 0, ns = 0, nl = 0;
  const pit = (i, s) => !isNaN(td.pitLat[i]) && Math.sign(td.pitLat[i]) === (s ? -1 : 1), flat = (x, z, m) => { const h = hf(x, z); return Math.abs(hf(x + m, z) - h) < 0.35 && Math.abs(hf(x - m, z) - h) < 0.35 && Math.abs(hf(x, z + m) - h) < 0.35 && Math.abs(hf(x, z - m) - h) < 0.35; }, used = (this.planted || []).map(p => [p[0], p[1], .3]), clear = (x, z, m) => { for (const u of used) if ((u[0] - x) ** 2 + (u[1] - z) ** 2 < (m + u[2]) ** 2) return false; return !(td.realStandPolys || []).some(Q => pointInPoly(x, z, Q)); }, stand = (i, s) => (td.stands || []).some(q => q.side === (s ? -1 : 1) && td.fwd(q.from, i) <= td.fwd(q.from, q.to) + 6);
  // a car seen as slices from tail to nose: [z, half width, sill, waist, roof, half roof width], smoothed into a rounded body
  const KINDS = [[[-2.1, .72, .44, .74, .74, .62], [-1.95, .85, .28, .92, .92, .7], [-1.35, .9, .2, .96, 1.2, .58], [-.75, .9, .2, .95, 1.44, .58], [.25, .9, .2, .94, 1.45, .59], [.95, .9, .2, .93, 1.05, .68], [1.35, .89, .21, .89, .89, .74], [1.85, .82, .26, .76, .76, .66], [2.08, .66, .36, .58, .58, .54]], [[-1.76, .7, .46, .82, .82, .6], [-1.68, .82, .28, .98, 1.28, .56], [-1.1, .84, .2, .98, 1.5, .6], [.2, .84, .2, .96, 1.5, .61], [.95, .84, .2, .95, 1.05, .68], [1.25, .82, .22, .9, .9, .7], [1.6, .74, .28, .76, .76, .6], [1.76, .6, .38, .6, .6, .5]], [[-2.32, .82, .42, .92, .92, .7], [-2.22, .94, .3, 1.1, 1.6, .7], [-1.3, .97, .24, 1.1, 1.78, .72], [.3, .97, .24, 1.08, 1.76, .72], [1.05, .97, .24, 1.06, 1.2, .78], [1.4, .95, .25, 1.03, 1.03, .8], [2.05, .88, .32, .9, .9, .72], [2.28, .72, .44, .72, .72, .6]]].map(K => { const o = [], n = 3, at = i => K[clamp(i, 0, K.length - 1)]; for (let i = 0; i < K.length - 1; i++) for (let k = 0; k < n; k++) { const t = k / n, a = at(i - 1), b = at(i), c = at(i + 1), d = at(i + 2); o.push(b.map((_, q) => { const v = .5 * (2 * b[q] + (c[q] - a[q]) * t + (2 * a[q] - 5 * b[q] + 4 * c[q] - d[q]) * t * t + (3 * b[q] - a[q] - 3 * c[q] + d[q]) * t * t * t); return clamp(v, Math.min(b[q], c[q]) - .015, Math.max(b[q], c[q]) + .015); })); } o.push(K[K.length - 1]); return o; });
  const smooth = (m, from) => { const H = new Map(); for (let v = from; v < m.count; v++) { const k = Math.round(m.p[v * 3] * 400) + ',' + Math.round(m.p[v * 3 + 1] * 400) + ',' + Math.round(m.p[v * 3 + 2] * 400); (H.get(k) || H.set(k, []).get(k)).push(v); } const N2 = m.n.slice(from * 3); for (const L of H.values()) for (const v of L) { let x = 0, y = 0, z = 0; const a = (v - from) * 3; for (const w of L) { const b = (w - from) * 3; if (N2[a] * N2[b] + N2[a + 1] * N2[b + 1] + N2[a + 2] * N2[b + 2] > .55) { x += N2[b]; y += N2[b + 1]; z += N2[b + 2]; } } const l = Math.hypot(x, y, z) || 1; m.n[v * 3] = x / l; m.n[v * 3 + 1] = y / l; m.n[v * 3 + 2] = z / l; } };
  const COL = [[232, 232, 230], [24, 25, 28], [128, 132, 138], [60, 64, 70], [196, 198, 202], [150, 22, 26], [22, 44, 92], [20, 62, 44], [210, 200, 178], [88, 20, 30]];
  const car = (x, z, yaw, kind, col) => { const y = hf(x, z), K = KINDS[kind], cs = Math.cos(yaw), sn = Math.sin(yaw), P = (a, b, c) => [x + a * cs + c * sn, y + b, z - a * sn + c * cs], gl = [13, 16, 20], from = C.count; const ring = k => [[k[1] * .93, k[2]], [k[1] * 1.0, k[2] + (k[3] - k[2]) * .42], [k[1] * .985, k[3] - (k[3] - k[2]) * .16], [k[1] * .9, k[3]]];
    for (let i = 0; i < K.length - 1; i++) { const a = K[i], b = K[i + 1], A = ring(a), B = ring(b), cab = a[4] - a[3] > .05 || b[4] - b[3] > .05, slope = Math.abs(b[4] - a[4]) / (b[0] - a[0]); for (const s of [1, -1]) { const q = (u, v, c) => { const p = [P(s * u[0][0], u[0][1], a[0]), P(s * v[0][0], v[0][1], b[0]), P(s * v[1][0], v[1][1], b[0]), P(s * u[1][0], u[1][1], a[0])]; s > 0 ? C.quad(p[1], p[0], p[3], p[2], c) : C.quad(p[0], p[1], p[2], p[3], c); }; for (let k = 0; k < 3; k++) q([A[k], A[k + 1]], [B[k], B[k + 1]], k ? col : col.map(v => v * .8)); if (cab) q([[a[1] * .9, a[3]], [a[5], a[4]]], [[b[1] * .9, b[3]], [b[5], b[4]]], (i === 10 || slope > .9 && i < 5) ? col : gl); }
      const wa = cab ? a[5] : a[1] * .9, wb = cab ? b[5] : b[1] * .9, ya = cab ? a[4] : a[3], yb = cab ? b[4] : b[3]; C.quad(P(wa, ya, a[0]), P(-wa, ya, a[0]), P(-wb, yb, b[0]), P(wb, yb, b[0]), cab && slope > .3 ? gl : col); }
    smooth(C, from); const e = K[K.length - 1], t = K[0]; C.quad(P(e[1], e[2], e[0]), P(-e[1], e[2], e[0]), P(-e[1] * .9, e[3], e[0]), P(e[1] * .9, e[3], e[0]), [22, 24, 27]); C.quad(P(-t[1], t[2], t[0]), P(t[1], t[2], t[0]), P(t[1] * .9, t[3], t[0]), P(-t[1] * .9, t[3], t[0]), col.map(v => v * .7));
    for (const s of [1, -1]) { const f = K[K.length - 3], h = K[2]; C.quad(P(s * f[1] * .96, f[3] - .2, f[0] + .06), P(s * e[1] * .5, e[3] - .07, e[0] + .02), P(s * e[1] * .5, e[3] + .04, e[0] - .02), P(s * f[1] * .93, f[3] - .06, f[0]), [226, 230, 234]); C.quad(P(s * h[1] * .99, h[3] - .28, h[0]), P(s * t[1] * .72, t[3] - .14, t[0] - .015), P(s * t[1] * .72, t[3] - .02, t[0] - .015), P(s * h[1] * .97, h[3] - .1, h[0]), [120, 8, 10]); }
    const wz = e[0] * .66, w = .9 * (kind === 2 ? 1.08 : kind === 1 ? .94 : 1); for (const zz of [wz, -wz]) for (const s of [1, -1]) { const disc = (o, R, c, k = 12, c2 = c) => { const h = P(s * o, .33, zz); for (let q = 0; q < k; q++) { const a0 = q / k * 6.283, a1 = (q + 1) / k * 6.283; M.tri(h, P(s * o, .33 + Math.sin(a0) * R, zz + Math.cos(a0) * R), P(s * o, .33 + Math.sin(a1) * R, zz + Math.cos(a1) * R), q % 2 ? c : c2); } }; disc(w + .004, .39, [9, 9, 10]); M.tube(P(s * (w - .2), .33, zz), P(s * (w + .02), .33, zz), .325, [18, 18, 19], 14); disc(w + .022, .325, [20, 20, 21]); disc(w + .03, .215, [142, 145, 150], 10, [70, 72, 76]); } M.box(x, y + .2, z, w * 1.6, .12, wz * 3.1, [10, 10, 11], yaw); };
  const scooter = (x, z, yaw, col) => { const y = hf(x, z), cs = Math.cos(yaw), sn = Math.sin(yaw), P = (a, b, c) => [x + a * cs + c * sn, y + b, z - a * sn + c * cs], B = (a, b, c, sx, sy, sz, k) => { const p = P(a, b, c); C.box(p[0], p[1], p[2], sx, sy, sz, k, yaw); }; for (const q of [-.62, .62]) M.tube(P(-.06, .24, q), P(.06, .24, q), .24, [18, 18, 19], 10); B(0, .5, -.5, .3, .34, .72, col); B(0, .36, .08, .32, .08, .6, [30, 30, 32]); B(0, .72, -.42, .26, .12, .7, [22, 22, 24]); C.quad(P(-.2, .36, .42), P(.2, .36, .42), P(.13, .95, .5), P(-.13, .95, .5), col); M.tube(P(0, .3, .62), P(0, 1.02, .46), .035, [60, 60, 62], 6); M.tube(P(-.32, 1.03, .45), P(.32, 1.03, .45), .02, [30, 30, 30], 5); C.quad(P(-.17, 1, .52), P(.17, 1, .52), P(.13, 1.36, .4), P(-.13, 1.36, .4), [60, 70, 80]); };
  const lamp = (x, z, dx, dz) => { const y = hf(x, z), G = [44, 50, 48]; M.tube([x, y - .2, z], [x, y + .9, z], .11, G, 8, .09); M.tube([x, y + .9, z], [x, y + 7.2, z], .07, G, 8, .05); let p = [x, y + 7.2, z]; for (let k = 1; k <= 5; k++) { const a = k / 5 * 1.45, q = [x + dx * 1.7 * Math.sin(a), y + 7.2 + .8 * (1 - Math.cos(a)) * 1.1, z + dz * 1.7 * Math.sin(a)]; M.tube(p, q, .045, G, 6); p = q; } M.box(p[0], p[1] - .05, p[2], .3, .1, .62, G, Math.atan2(dx, dz)); C.box(p[0], p[1] - .11, p[2], .22, .03, .5, [250, 240, 214], Math.atan2(dx, dz)); nl++; };
  const parasol = (x, z) => { const y = hf(x, z), c = r() < .5 ? [226, 218, 200] : r() < .5 ? [148, 32, 30] : [30, 62, 52]; M.tube([x, y, z], [x, y + 2.75, z], .03, [120, 96, 70], 6); for (let q = 0; q < 8; q++) { const a0 = q * .7854, a1 = a0 + .7854, p = a => [x + Math.cos(a) * 1.55, y + 2.25, z + Math.sin(a) * 1.55]; M.tri([x, y + 2.8, z], p(a1), p(a0), c); const l = p(a0), m = p(a1); M.quad(l, m, [m[0], m[1] - .16, m[2]], [l[0], l[1] - .16, l[2]], c.map(v => v * .85)); } M.tube([x, y + .7, z], [x, y + .74, z], .45, [232, 230, 224], 12); for (let q = 0; q < 4; q++) { const a = q * 1.571 + .4, cx = x + Math.cos(a) * .85, cz = z + Math.sin(a) * .85; M.box(cx, y + .45, cz, .42, .05, .42, [92, 70, 48], -a); M.box(cx + Math.cos(a) * .2, y + .7, cz + Math.sin(a) * .2, .04, .5, .42, [92, 70, 48], -a); for (const [o, e] of [[.17, .17], [-.17, .17], [.17, -.17], [-.17, -.17]]) M.box(cx + o, y + .22, cz + e, .035, .45, .035, [60, 48, 36], 0); } };
  const flag = (x, z, dx, dz, k) => { const y = hf(x, z); M.tube([x, y - .2, z], [x, y + 8.5, z], .05, [206, 208, 210], 7, .035); const F = [[[200, 24, 34], [240, 240, 238]], [[240, 240, 238], [200, 24, 34]], [[26, 50, 120], [240, 200, 40]]][k % 3], n = 6; for (let a = 0; a < n; a++) for (let b = 0; b < 2; b++) { const pt = (u, v) => { const w = Math.sin(u * 5 + k) * .16 * u; return [x + dx * (u * 1.9 + .05) - dz * w, y + 8.4 - v * 1.25 - u * .18, z + dz * (u * 1.9 + .05) + dx * w]; }; M.quad(pt(a / n, (b + 1) / 2), pt((a + 1) / n, (b + 1) / 2), pt((a + 1) / n, b / 2), pt(a / n, b / 2), F[b]); } };
  for (let s = 0; s < 2; s++) { const sg = s ? -1 : 1; let run = 0;
    for (let i = s * st(13); i < N; i += st(27)) { if (pit(i, s) || stand(i, s) || (i > 290 && i < 500)) continue; const p = td.pointAt(i, sg * (td.wallOff[s][i] + 2.5)); if (!clear(p[0], p[1], .6) || !free(p[0], p[1], .8)) continue; lamp(p[0], p[1], -td.n[i][0] * sg, -td.n[i][1] * sg); used.push([p[0], p[1], .5]); }
    for (let i = 0; i < N; i += st(17)) { if (pit(i, s) || stand(i, s) || !(i > 1050 && i < 1330 || i > 1560 || i < 60 || i > 600 && i < 720)) continue; const p = td.pointAt(i, sg * (td.wallOff[s][i] + 3.1)); if (clear(p[0], p[1], .8) && free(p[0], p[1], .8)) { flag(p[0], p[1], td.t[i][0], td.t[i][1], Math.floor(i / st(17))); used.push([p[0], p[1], .4]); } }
    for (const off of [5.6, 12.5]) for (let i = 0; i < N; i += st(off < 6 ? 6.2 : 5.9)) { if (run <= 0) run = r() < .5 ? -Math.floor(3 + r() * 8) : Math.floor(3 + r() * 9); if (run < 0) { run++; continue; } run--; if (pit(i, s) || stand(i, s)) continue; const p = td.pointAt(i, sg * (td.wallOff[s][i] + off)); if (!clear(p[0], p[1], 2.4) || !free(p[0], p[1], 3) || !flat(p[0], p[1], 2)) continue; const yaw = Math.atan2(td.t[i][0], td.t[i][1]) + (r() < .5 ? Math.PI : 0) + (r() - .5) * .05;
      if (r() < .13) { for (let q = 0; q < 5; q++) { const u = (q - 2) * .85, x = p[0] + td.t[i][0] * u, z = p[1] + td.t[i][1] * u; scooter(x, z, yaw + 1.35, COL[Math.floor(r() * COL.length)]); ns++; } } else { const k = r(); car(p[0], p[1], yaw, k < .5 ? 0 : k < .78 ? 1 : 2, COL[Math.floor(r() * COL.length)]); nc++; } used.push([p[0], p[1], 2.2]); }
    for (let i = 5; i < N; i += st(19)) { if (pit(i, s) || stand(i, s)) continue; const p = td.pointAt(i, sg * (td.wallOff[s][i] + 8 + r() * 3)); if (!clear(p[0], p[1], 2) || !free(p[0], p[1], 2) || !flat(p[0], p[1], 1.6)) continue; if (r() < .5) { parasol(p[0], p[1]); used.push([p[0], p[1], 1.6]); } else { const y = hf(p[0], p[1]); M.box(p[0], y + .3, p[1], 1.5, .62, 1.5, [168, 158, 142], Math.atan2(td.t[i][0], td.t[i][1])); tree(p[0], p[1], 'bush', 1.7); used.push([p[0], p[1], 1.4]); } } }
  const mc = makeMaterial({ gloss: 0.86, clearCoat: true, metal: 0.15 }); if (C.count) root.addChild(meshEntity(app, 'CB cars', this.lin(C), mc, { castShadows: true })); if (M.count) root.addChild(meshEntity(app, 'CB street', this.lin(M), makeMaterial({ gloss: 0.4 }), { castShadows: true })); this.info += ', ' + nc + ' parked cars, ' + ns + ' scooters, ' + nl + ' lamps';
},
fans(app) {
  return canvasTex(app, 2048, 1024, (g, W, H) => { const r = mulberry32(17), rows = 8, rh = H / rows; const K = [[156, 28, 30], [190, 188, 182], [40, 46, 62], [28, 30, 34], [96, 112, 132], [178, 162, 132], [64, 84, 66], [196, 120, 60], [120, 34, 44], [58, 92, 140], [210, 206, 198], [92, 74, 62], [188, 164, 60], [140, 142, 146]], S = [[224, 178, 146], [206, 156, 122], [170, 118, 84], [122, 80, 54], [82, 54, 38]], HR = [[38, 28, 22], [82, 56, 36], [24, 22, 22], [150, 118, 76], [128, 124, 120]], c = (a, k = 1) => 'rgb(' + a.map(v => Math.round(Math.min(255, v * k))).join() + ')';
    g.fillStyle = '#3c3b3a'; g.fillRect(0, 0, W, H); for (let q = 0; q < rows; q++) { const y = q * rh; g.save(); g.beginPath(); g.rect(0, y, W, rh); g.clip(); const gr = g.createLinearGradient(0, y, 0, y + rh); gr.addColorStop(0, '#1d1c1c'); gr.addColorStop(.75, '#2c2b2a'); gr.addColorStop(.92, '#6a6864'); gr.addColorStop(1, '#4a4845'); g.fillStyle = gr; g.fillRect(0, y, W, rh); g.translate(0, y); g.scale(64, rh / 1.1); // metres now
      for (const L of [0, 1]) for (let x = L * .22 - .1; x < 32.2; x += .44 + r() * .16) { if (r() < .07) continue; const t = K[Math.floor(r() * K.length)], sk = S[Math.floor(r() * S.length)], hr = HR[Math.floor(r() * HR.length)], up = r() < .16 ? .14 : 0, by = (L ? .43 : .30) - up, k = L ? 1 : .62, w = .19 + r() * .04; 
        g.fillStyle = c([44, 48, 62], k * (.5 + r() * .5)); g.fillRect(x - w * .85, by + .42, w * .75, .3); g.fillRect(x + w * .1, by + .42, w * .75, .3);
        const b = g.createLinearGradient(x - w, 0, x + w, 0); b.addColorStop(0, c(t, k * .6)); b.addColorStop(.35, c(t, k * 1.05)); b.addColorStop(1, c(t, k * .5)); g.fillStyle = b; g.beginPath(); g.moveTo(x - w * .4, by); g.quadraticCurveTo(x - w * 1.1, by + .03, x - w * 1.12, by + .2); g.lineTo(x - w * .95, by + .46); g.lineTo(x + w * .95, by + .46); g.lineTo(x + w * 1.12, by + .2); g.quadraticCurveTo(x + w * 1.1, by + .03, x + w * .4, by); g.fill();
        g.lineCap = 'round'; g.lineWidth = .07; g.strokeStyle = c(sk, k * .85); g.beginPath(); if (r() < .1) { g.moveTo(x - w, by + .1); g.lineTo(x - w * 1.3, by - .2); g.moveTo(x + w, by + .1); g.lineTo(x + w * 1.2, by - .22); } else { g.moveTo(x - w, by + .22); g.lineTo(x - w * .4, by + .4); g.moveTo(x + w, by + .22); g.lineTo(x + w * .4, by + .4); } g.stroke();
        g.fillStyle = c(sk, k * .7); g.fillRect(x - .035, by - .05, .07, .08); const hd = g.createRadialGradient(x - .03, by - .13, .01, x, by - .11, .1); hd.addColorStop(0, c(sk, k * 1.1)); hd.addColorStop(1, c(sk, k * .62)); g.fillStyle = hd; g.beginPath(); g.ellipse(x, by - .12, .075, .098, 0, 0, 7); g.fill(); const cap = r(); g.fillStyle = cap < .35 ? c(K[Math.floor(r() * K.length)], k) : c(hr, k); g.beginPath(); g.ellipse(x, by - .155, .082, .072, 0, Math.PI * .98, Math.PI * 2.02); g.fill(); if (cap < .35) g.fillRect(x - .1, by - .16, .16, .016); if (r() < .4) { g.fillStyle = 'rgba(12,12,14,.85)'; g.fillRect(x - .06, by - .135, .12, .026); } }
      g.restore(); g.fillStyle = 'rgba(0,0,0,.28)'; g.fillRect(0, y, W, rh * .1); }
    const im = g.getImageData(0, 0, W, H), d = im.data; for (let i = 0; i < d.length; i += 4) { const n = (r() - .5) * 16; d[i] += n; d[i + 1] += n; d[i + 2] += n; } g.putImageData(im, 0, 0); }, true);
},
unmirror(e, td) {
  if (!e || !e.render) return; const m = e.render.meshInstances[0].mesh, P = [], U = []; m.getPositions(P); m.getUvs(0, U); if (!U.length) return; const g = new SpatialGrid(30); for (let i = 0; i < td.N; i++) g.add(td.c[i][0], td.c[i][1], i); let n = 0;
  for (let v = 0; v + 3 < P.length / 3; v += 4) { let a = 0, b = 0; for (let k = 1; k < 4; k++) { if (U[(v + k) * 2] < U[(v + a) * 2] - 1e-4) a = k; if (U[(v + k) * 2] > U[(v + b) * 2] + 1e-4) b = k; } if (a === b) continue; const T = [P[(v + b) * 3] - P[(v + a) * 3], P[(v + b) * 3 + 2] - P[(v + a) * 3 + 2]], x = P[v * 3], z = P[v * 3 + 2]; let best = 1e9, j = -1; for (const q of g.near(x, z)) { const c = td.c[q], d = (c[0] - x) ** 2 + (c[1] - z) ** 2 + (Math.abs(td.h[q] - P[v * 3 + 1]) > 3 ? 2000 : 0); if (d < best) { best = d; j = q; } } if (j < 0) continue; const nx = td.c[j][0] - x, nz = td.c[j][1] - z; if (T[0] * nz - T[1] * nx > 0) continue; const s = 1; for (let k = 0; k < 4; k++) U[(v + k) * 2] = s - U[(v + k) * 2]; n++; }
  if (n) { m.setUvs(0, U); m.update(); } return n;
},
apex(game) {
  const td = game.td, root = game.scene.root, N = td.N, W = new MB(); W.noHF = true; let done = -99;
  for (let i = 0; i < N; i++) { const R = Math.abs(1 / (td.k[i] || 1e-6)); if (R > 9 || i - done < 40) continue; let j = i; for (let q = i; q < i + 24; q++) if (Math.abs(td.k[td.idx(q)]) > Math.abs(td.k[td.idx(j)])) j = q; done = j; j = td.idx(j);
    const d1 = s => { const p = td.pointAt(j, s * 6), a = td.c[td.idx(j - 8)], b = td.c[td.idx(j + 8)]; return Math.hypot(p[0] - a[0], p[1] - a[1]) + Math.hypot(p[0] - b[0], p[1] - b[1]); }, sg = d1(1) < d1(-1) ? 1 : -1, hw = td.hw, S = 15;
    const inner = (x, y, z, lo, s = S) => { let b = 1e9, q = 0; for (let w = -S - 12; w <= S + 12; w++) { const c = td.c[td.idx(j + w)], d = Math.hypot(c[0] - x, c[1] - z); if (d < b) { b = d; q = w; } } if (Math.abs(q) > s || b > 13) return false; const k = td.idx(j + q); if (lo === 5 && b < hw + 1.7 && Math.abs(td.h[k] - y) < 5.5) return true; if (b < lo) return false; const c = td.c[k], n = td.n[k]; return Math.abs(td.h[k] - y) < 5.5 && ((x - c[0]) * n[0] + (z - c[1]) * n[1]) * sg > 0; };
    for (const [nm, lo] of [['Barriers', 5], ['Barrier Faces', 5], ['Armco', 5], ['CatchFence', 5], ['Sponsors', 5], ['Markings', hw + 0.12], ['Posts', 5], ['People', 5]]) for (const e of root.find(x => x.name === nm && x.render)) { const m = e.render.meshInstances[0].mesh, V = [], I = []; m.getPositions(V); m.getIndices(I); const bad = new Uint8Array(V.length / 3); let n = 0; for (let v = 0; v < bad.length; v++) if (inner(V[v * 3], V[v * 3 + 1], V[v * 3 + 2], lo, nm === 'Posts' || nm === 'People' ? S + 11 : S)) { bad[v] = 1; n++; } if (!n) continue; for (let q = 0; q < I.length; q += 3) if (bad[I[q]] || bad[I[q + 1]] || bad[I[q + 2]]) { const k = I[q]; I[q] = I[q + 1] = I[q + 2] = k; } m.setIndices(I); m.update(); }
    for (const nm of ['Board1', 'Board2', 'Board3']) for (const e of root.find(x => x.name === nm && x.render)) { for (const q of e.render.meshInstances) { const p = q.aabb.center; if (inner(p.x, p.y - 1, p.z, 4, S + 11)) { q.visible = false; e.render.enabled = false; } } }
    const ring = o => { const L = []; for (let w = -S; w <= S; w += 0.5) { const f = Math.floor(w), t = w - f, a = td.pointAt(td.idx(j + f), sg * o), b = td.pointAt(td.idx(j + f + 1), sg * o), p = [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t], h = td.h[td.idx(j + f)] * (1 - t) + td.h[td.idx(j + f + 1)] * t; let m = 1e9; for (let q = -S - 14; q <= S + 14; q++) { const c = td.c[td.idx(j + q)]; m = Math.min(m, Math.hypot(c[0] - p[0], c[1] - p[1])); } if (m > o - 0.16) L.push([p[0], h, p[1]]); } const D = [L[0]]; for (const p of L) if (Math.hypot(p[0] - D[D.length - 1][0], p[2] - D[D.length - 1][2]) > 0.45) D.push(p); return D; };
    const up = (p, y) => [p[0], p[1] + y, p[2]], K0 = ring(hw + 0.1), B = ring(hw + 2), gap = (x, z) => { let m = 1e9; for (let q = -S - 14; q <= S + 14; q++) { const c = td.c[td.idx(j + q)]; m = Math.min(m, Math.hypot(c[0] - x, c[1] - z)); } return m; };
    const push = (L, o, w) => L.map((p, q) => { const a = L[Math.max(0, q - 1)], b = L[Math.min(L.length - 1, q + 1)], l = Math.hypot(b[0] - a[0], b[2] - a[2]) || 1; let nx = (b[2] - a[2]) / l, nz = -(b[0] - a[0]) / l; if (gap(p[0] + nx * 0.3, p[2] + nz * 0.3) < gap(p[0] - nx * 0.3, p[2] - nz * 0.3)) { nx = -nx; nz = -nz; } let e = w; while (e > 0.05 && gap(p[0] + nx * e, p[2] + nz * e) < o + e * 0.93 - 0.1) e -= 0.1; e = Math.max(e, 0); return [p[0] + nx * e, p[1], p[2] + nz * e]; });
    const K1 = push(K0, hw + 0.1, 1.35), T = push(B, hw + 2, 0.7);
    let arc = 0; for (let q = 0; q < K0.length - 1; q++) { const a = K0[q], b = K0[q + 1], c = K1[q + 1], d = K1[q], col = Math.floor(arc / 2.2) % 2 ? [178, 30, 34] : [222, 220, 214]; W.quad(up(a, .03), up(b, .03), up(c, .075), up(d, .075), col); arc += Math.hypot(b[0] - a[0], b[2] - a[2]); }
    arc = 0; for (let q = 0; q < B.length - 1; q++) { const a = B[q], b = B[q + 1], c = T[q + 1], d = T[q], k = Math.floor(arc / 2.4) % 2, col = k ? [30, 62, 158] : [176, 26, 32]; W.quad(up(a, -.5), up(b, -.5), up(b, .42), up(a, .42), col); W.quad(up(a, .42), up(b, .42), up(b, .66), up(a, .66), [226, 224, 218]); W.quad(up(a, .66), up(b, .66), up(b, 1.12), up(a, 1.12), col); W.quad(up(a, 1.12), up(b, 1.12), up(c, 1.12), up(d, 1.12), col.map(v => v * .9)); W.quad(up(c, -4), up(d, -4), up(d, 1.12), up(c, 1.12), col.map(v => v * .7)); arc += Math.hypot(b[0] - a[0], b[2] - a[2]); } }
  if (W.count) root.addChild(meshEntity(game.app, 'CB apex', this.lin(W), this.grime(makeMaterial({ gloss: 0.4 }), 'barrier'), { castShadows: true }));
},
finish(game) {
  const td = game.td, root = game.scene.root, app = game.app, mat = (n, f) => { for (const e of root.find(x => x.name === n && x.render)) for (const mi of e.render.meshInstances) f(mi.material, e); };
  try { this.apex(game); } catch (e) { console.warn('city apex', e); }
  this.unmirror(root.findByName('Barrier Faces'), td); this.unmirror(root.findByName('Sponsors'), td);
  for (const n of ['Barrier Faces', 'Barriers', 'Armco', 'Sponsors', 'Buildings']) mat(n, m => this.grime(m, 'barrier')); mat('Markings', m => { this.grime(m, 'paint'); }); mat('Asphalt', m => this.grime(m, 'road'));
  mat('Crowd', m => { m.diffuseMap = this.fans(app); m.diffuse = new pc.Color(0.8, 0.78, 0.76); m.gloss = 0.1; m.update(); }); mat('People', m => { m.diffuse = new pc.Color(0.5, 0.47, 0.44); m.update(); });
  // distance boards: show the number to drivers coming towards them, not mirrored from behind
  for (const nm of ['Board1', 'Board2', 'Board3']) for (const e of root.find(x => x.name === nm && x.render)) for (const mi of e.render.meshInstances) { const V = [], I = []; mi.mesh.getPositions(V); mi.mesh.getIndices(I); const M = e.getWorldTransform(), p = k => M.transformPoint(new pc.Vec3(V[I[k] * 3], V[I[k] * 3 + 1], V[I[k] * 3 + 2])), a = p(0), n = new pc.Vec3().cross(p(1).sub(a), p(2).sub(a)); let b = 1e9, j = 0; td.c.forEach((c, i) => { const d = (c[0] - a.x) ** 2 + (c[1] - a.z) ** 2 + (td.h[i] - a.y) ** 2 * 9; if (d < b) { b = d; j = i; } }); mi.material = mi.material.clone(); mi.material.twoSidedLighting = false; mi.material.cull = -(n.x * td.t[j][0] + n.z * td.t[j][1]) > 0 ? pc.CULLFACE_BACK : pc.CULLFACE_FRONT; mi.material.update(); }
  mat('CatchFence', m => { m.opacityMapTiling = new pc.Vec2(13, 13); m.diffuse = new pc.Color(0.2, 0.21, 0.22); m.opacity = 0.42; m.update(); });
  mat('g3d', m => this.grime(m, 'scan')); mat('g3dRefl', m => this.grime(m, 'scan'));
  mat('Real Tunnels', m => { m.diffuse = new pc.Color(0.4, 0.38, 0.35); this.grime(m, 'barrier'); });
  this.lod = []; let n = 0; for (const [nm, s, far, wide] of [['CB walls', 140], ['CB trim', 140], ['CB fine', 70, 130], ['CB glass', 180], ['CB rails', 140, 260], ['CB leaves', 140], ['CB trunks', 200, 300], ['CB paving', 200], ['CB soil', 240], ['CB cars', 120, 260], ['CB street', 120, 220], ['People', 90, 170], ['g3d', 300, 0, 1200], ['g3dRefl', 500, 0, 1500]]) for (const e of root.find(x => x.name === nm && x.render)) n += this.chunks(e, s, far, wide); this.info += ', ' + n + ' chunks';
},
assets: "https://raw.githubusercontent.com/1maxcole1-cmyk/f1-racer/main/textures/"
};

function g3dStart(app, td, root, theme) {
const g = window.f1; if (g && g.settings && g.settings.real3d === false) return;
const night = g && g.settings && (g.settings.tod === 'night' || (g.settings.tod === 'auto' && theme.time === 'night'));
loadGoogle3D(app, td, root, { night, radius: 1400, onReady: (cr) => { g3dSwap(root, td); try { CITY.start(g); } catch (e) { console.warn('city look', e); } try { const hud = g && g.hud && g.hud.root; if (hud) { let el = document.getElementById('g3dAttr'); if (!el) { el = document.createElement('div'); el.id = 'g3dAttr'; el.style.cssText = 'position:absolute;right:.6em;bottom:.35em;font:600 10px Arial;color:#fff;text-shadow:0 1px 2px #000;opacity:.85;pointer-events:none'; hud.appendChild(el); } el.textContent = 'Google · 3D map data ' + (cr || 'Google') + ' · Cesium ion'; } } catch (e) { } } }).catch(e => { td.g3d = 'off: ' + e.message; });
}


// =====================================================================
//  GAME
// =====================================================================
const GEAR_VTOP = [0, 25.5, 35.5, 44.5, 53.5, 62.5, 72.5, 83.5, 96.5]; // m/s at 12 500 rpm
const AI_LEVELS = { Rookie: [0.77, 0.85], Pro: [0.88, 0.945], Legend: [0.95, 1.0] };
let CAL = 0.92; // calibration: fraction of the ideal-model speed the real car can hold (measured with an autopilot)

export class F1Game extends pc.Script {
static scriptName = 'f1Game';

initialize() {
const app = this.app;
app.on('prerender', () => { const d = this._cdt || 0; this._cdt = 0; CITY.frame(this, Math.min(d, 0.05)); }, this); this.on('destroy', () => app.off('prerender', null, this));
window.f1 = this; // handy for debugging from the console
this.settings = { mode: 'race', track: 'default', seed: 1, laps: 5, ai: 'Pro', tc: true, abs: true, line: false, autoGear: true, compound: 'M', grid: 6, quali: true, real3d: true, track: 'lakeside', units: 'kmh', volume: 80, ghostOn: true, steer: 'keys', mouseSens: 1, gfx: 'high', weather: 'auto', tod: 'auto', voice: false, champ: false, intro: true };
try { const s = JSON.parse(localStorage.getItem('f1racer.settings') || 'null'); if (s) Object.assign(this.settings, s); } catch (e) { }
if (this.settings.cfgV !== 2) { this.settings.voice = false; this.settings.cfgV = 2; }
try { this.records = JSON.parse(localStorage.getItem('f1racer.records') || '{}'); } catch (e) { this.records = {}; }

// --- hide the old buggy demo pieces ---
for (const n of ['Car Graphics', 'Desert', 'Collision', 'User Interface']) { const e = app.root.findByName(n); if (e) e.enabled = false; }
this.phys = app.root.findByName('Car Physics');
this.veh = this.phys.script.vehicle;
if (this.phys.script.vehicleControls) this.phys.script.vehicleControls.enabled = false;
if (this.phys.script.actionPhysicsReset) this.phys.script.actionPhysicsReset.enabled = false;
const vrOff = this.phys.findByName('VR Camera Offset'); if (vrOff) vrOff.enabled = false;

// --- physics: 120 Hz steps so fast cars can't tunnel through walls ---
if (app.systems.rigidbody) { app.systems.rigidbody.fixedTimeStep = 1 / 180; app.systems.rigidbody.maxSubSteps = 20; }
// --- camera ---
this.cam = app.root.findByName('Follow Camera');
if (this.cam.script && this.cam.script.followCamera) this.cam.script.followCamera.enabled = false;
this.cam.reparent(app.root); this.cam.setLocalScale(1, 1, 1);
this.cam.camera.farClip = 9000; this.cam.camera.nearClip = 0.1; this.cam.camera.fov = 62;
this.camModes = ['cockpit', 'tcam', 'chase', 'far', 'tv', 'heli']; this.camMode = 2; this.camPos = new pc.Vec3(); this.camInit = false;

// --- light ---
const light = app.root.findByName('Light');
if (light && light.light) { const L = light.light; L.shadowDistance = 140; L.numCascades = 3; L.cascadeDistribution = 0.6; L.shadowResolution = 2048; L.intensity = 1.6; L.color = new pc.Color(1, 0.96, 0.9); L.shadowBias = 0.12; L.normalOffsetBias = 0.04; if (pc.SHADOW_PCF3_32F != null) L.shadowType = pc.SHADOW_PCF3_32F; light.setEulerAngles(48, -35, 0); }
this.applyGraphics();
app.scene.exposure = 1.0; app.scene.skyboxIntensity = 1.5;

// --- player car visuals ---
this.model = buildCarModel(app, TEAMS[0], {});
this.phys.addChild(this.model);
this.wheelVis = [];
for (let i = 0; i < 4; i++) {
const W = WHEELS[i]; const we = this.phys.findByName(W.name);
const wv = buildWheel(app, W.r, W.w, TEAMS[0], W.x > 0); we.addChild(wv); this.wheelVis.push(wv);
}
this.ghost = buildCarModel(app, TEAMS[0], { opacity: 0.32, wheels: true }); this.ghost.enabled = false; app.root.addChild(this.ghost);

// --- state ---
this.keys = {}; this.thr = 0; this.brk = 0; this.steer = 0; this.gear = 1; this.rpm = 4000; this.shiftT = 0;
this.tyres = [0, 1, 2, 3].map(() => ({ wear: 0, temp: 70 }));
this.battery = 4e6; this.ersMode = 1; this.ersModes = ['HARVEST', 'BALANCED', 'OVERTAKE'];
this.drsOpen = false; this.drsAngle = 0; this.drsAllowed = false; this.wingDamage = 0;
this.paused = true; this.state = 'menu'; this.time = 0;
this.skid = new SkidMarks(app);
this.debris = []; this.broken = { fw: false, rw: false, w: [false, false, false, false] }; this.impactLog = [];
this.audio = new F1Audio(); this.audio.vol = (this.settings.volume == null ? 80 : this.settings.volume) / 100; this.audio.muted = !!this.settings.muted;
this.snapshots = []; this.snapT = 0;
this.fx = new FX(this);
this.rain = new Rain(app); this.wetness = 0;
this.heli = new Helicopter(app); this.pitPlan = { box: false, compound: 'M' }; this.autoPit = null;

this.phys.rigidbody.on('contact', (r) => this.onContact(r));

// keyboard
this.mouseX = 0.5;
const mm = (e) => { this.mouseX = clamp(e.clientX / Math.max(1, window.innerWidth), 0, 1); }; window.addEventListener('mousemove', mm);
const kd = (e) => this.onKey(e, true), ku = (e) => this.onKey(e, false);
window.addEventListener('keydown', kd); window.addEventListener('keyup', ku);
const gesture = () => this.audio.start(); window.addEventListener('pointerdown', gesture); window.addEventListener('keydown', gesture);
this.on('destroy', () => { window.removeEventListener('keydown', kd); window.removeEventListener('keyup', ku); this.hud && this.hud.destroy(); });

try { const cd = JSON.parse(sessionStorage.getItem('f1racer.custom') || 'null'); if (cd && cd.pts) this.customDef = cd; } catch (e) { }
if (this.settings.track === 'custom' && !this.customDef) this.settings.track = 'lakeside';
this.applyProfile();
this.showGhost = this.settings.ghostOn !== false;
this.hud = new HUD(this);
this.loadTrack(this.makeTrack());
{ const td = this.td; const i = td.idx(td.startIdx - 30); this.placeCar(i, 0, 0); }
this.setSound(); installRadio(this);
this.hud.showMenu();
}

// ------------------------------------------------------------ track / session
loadTrack(td) {
CITY.stop(this);
if (this.scene) this.scene.root.destroy();
for (const a of (this.ai || [])) a.destroy();
this.ai = [];
this.td = td;
HF_BUILD = null; HF = null; { const id = td.def && td.def.id; CUR_THEME = THEMES[id] || (td.def && td.def.custom ? THEMES.custom : THEMES.random); }
this.scene = buildTrackScene(this.app, td);
addTrackPeople(this.app, td, this.scene.root);
this.env = buildScenery(this.app, td, CUR_THEME); this.scene.root.addChild(this.env.root); HF_BUILD = null; HF = td.hf;
this.rollWeather();
this.scene.root.racingLine.enabled = !!this.settings.line;
this.hud.setTrack(td);
this.tvCams = []; this.tvCamFor = null;
try { placeTvCams(this, td); } catch (e) { console.warn('tv cams', e); }
if (!this.tvCams.length) for (let i = 0; i < td.N; i += Math.round(220 / td.ds)) { const side = (i / 110) % 2 ? 1 : -1; const off = side * (td.hw + 16); const p = td.pointAt(i, off); this.tvCams.push(new pc.Vec3(p[0], 7 + hAt(p[0], p[1]), p[1])); }
}

startSession() {
const s = this.settings, td = this.td;
try { localStorage.setItem('f1racer.settings', JSON.stringify(s)); } catch (e) { }
if (s.mode === 'race' && s.quali !== false && !this._qualiNext && !(td.def && td.def.custom)) { s.mode = 'quali'; this._qEnd = false; setTimeout(() => this.hud.flash('QUALIFYING: 2 FLYING LAPS - SET YOUR BEST TIME', 4), 600); }
{ const qr_ = document.getElementById('f1qres'); if (qr_) qr_.style.display = 'none'; }
this.sc = null; if (this.scModel) this.scModel.enabled = false;
for (const a of this.ai) a.destroy(); this.ai = [];
this.time = 0; this.state = s.mode === 'race' ? 'grid' : 'running'; this.paused = false;
this.lapsDone = -1; this.lapStart = 0; this.lapTimes = []; this.bestLap = null; this.lastLap = null; this.lapValid = true;
this.sector = 0; this.sectorStart = 0; this.curSectors = [null, null, null]; this.bestSectors = [null, null, null]; this.lastSectors = [null, null, null];
this.sessionBestSectors = [null, null, null];
this.curSpeed = new Float32Array(td.N).fill(NaN); this.curTimeAt = new Float32Array(td.N).fill(NaN);
this.bestSpeed = null; this.bestTimeAt = null; this.ghostRec = []; this.ghostBest = null;
const key = this.trackKey();
if (this.records[key] && this.records[key].ghost && s.mode !== 'race' && s.mode !== 'quali') { const r = this.records[key]; this.bestLap = r.best; this.ghostBest = r.ghost; this.bestSpeed = Float32Array.from(r.speed); this.bestTimeAt = Float32Array.from(r.timeAt); this.bestSectors = r.sectors || [null, null, null]; }
this.trackLimits = 0; this.penalty = 0; this.finished = false; this.results = null; this.jumpStart = false; this.offTimer = 0; this.offCounted = false;
this.coach = { cur: null, grades: {}, lapReport: [] };
this.tyres = [0, 1, 2, 3].map(() => ({ wear: 0, temp: s.mode === 'race' ? 75 : 85 }));
this.compound = s.compound; if (this.weather) applyEnvironment(this, this.weather); if (this.wetness && !COMPOUNDS[this.compound].wet) this.compound = 'I'; this.setCompoundVisual();
this.battery = 4e6; this.wingDamage = 0; this.gear = 1; this.thr = 0; this.brk = 0; this.steer = 0; this.drsOpen = false;
this.pit = { state: 'none', t: 0 }; this.snapshots = []; this.skid.clear();
this.clearDebris(); this.repairAll(); this.fx && this.fx.clear(); this.app.timeScale = 1; this.hud.hideCrash && this.hud.hideCrash(); this.crashMenu = false; this._lastHit = -9; this.recentHitT = null; this.slowmo = 0; this.stuckT = 0; this.flipT = 0; this.shakeT = 0; this.dnf = false;
this.cps = {}; this.detect = {};
// grid / spawn
if (s.mode === 'race') {
const slot = clamp(s.grid - 1, 0, 19); const others = [];
for (let g = 0; g < 20; g++) if (g !== slot) others.push(g);
const Q_ = this._qualiNext && this._quali ? this._quali : null; const ents_ = Q_ ? Q_.order : raceEntries(this.playerTeam || TEAMS[0]);
const lv = AI_LEVELS[s.ai] || AI_LEVELS.Pro; const r = mulberry32(Date.now() & 0xffff);
others.forEach((g, k) => { const e = ents_[k]; if (!e) return; const skill = Q_ && e.pace ? e.pace : lv[1] - (lv[1] - lv[0]) * (g / 19) + (r() - 0.5) * 0.01; this.ai.push(new AIDriver(this, e, skill, td.grid[g])); });
this.placeCar(td.grid[slot].idx, td.grid[slot].off, 0);
this.gridPos = this.phys.getPosition().clone();
this.lightsT = 0; this.lightsOn = 0; this.lightsOutAt = 5 + 0.4 + Math.random() * 2.2;
} else {
const i = td.idx(td.straight.s + 3);
this.placeCar(i, td.rlo[i], s.mode === 'tt' ? Math.min(40, td.vIdeal[i] * 0.8) : 0);
}
this.cars = [{ isPlayer: true, game: this }, ...this.ai]; if (CITY.on) CITY.paint(this);
if (this.crew) this.crew.destroy(); this.crew = new PitCrew(this); this.pitPlan = { box: false, compound: this.compound === 'S' ? 'M' : this.compound === 'M' ? 'H' : 'M' }; this.autoPit = null; this.engineerT = 30; if (this.wetness) this.pitPlan.compound = 'I';
this.vsc = null; this._vLap = null; this._vFin = false; this.champDone = false; this.rainAt = (s.weather === 'auto' && s.mode === 'race' && !this.wetness && Math.random() < CUR_THEME.rain * 0.6) ? 50 + Math.random() * 140 : null;
this.ghost.enabled = false;
this.hud.hideMenu(); this.hud.onSessionStart();
this._pos = null; this._battleT = 8; this.raceFL = null; this._ltFinal = false; this._ltFin = false;
if (s.mode === 'race' && s.intro !== false) { this.state = 'intro'; this.introT = 0; this.introShot = -1; this.hud.setGameHud(false); }
}

applyGraphics() {
const hi = this.settings.gfx !== 'low';
try {
if (hi && !this.cameraFrame) {
const cf = new pc.CameraFrame(this.app, this.cam.camera);
cf.rendering.toneMapping = pc.TONEMAP_ACES; cf.rendering.samples = 4; cf.rendering.sharpness = 0.25;
cf.ssao.type = pc.SSAOTYPE_LIGHTING; cf.ssao.intensity = 0.6; cf.ssao.radius = 2.2; cf.ssao.samples = 10;
cf.bloom.intensity = 0.01; cf.bloom.blurLevel = 14;
cf.vignette.intensity = 0.28; cf.vignette.inner = 0.55; cf.vignette.outer = 1.15;
cf.grading.enabled = true; cf.grading.contrast = 1.07; cf.grading.saturation = 1.12; cf.grading.brightness = 1.02;
cf.update(); this.cameraFrame = cf;
} else if (!hi && this.cameraFrame) { this.cameraFrame.destroy(); this.cameraFrame = null; }
} catch (e) { console.warn('post-processing unavailable', e); this.cameraFrame = null; }
const light = this.app.root.findByName('Light'); if (light && light.light) { light.light.numCascades = hi ? 3 : 1; light.light.shadowResolution = hi ? 2048 : 1024; light.light.shadowDistance = hi ? 140 : 60; }
}

makeTrack() {
const s = this.settings; if (s.track === 'random') return randomTrackDef(s.seed); if (s.track === 'custom' && this.customDef) return new TrackData(this.customDef);
const def = CIRCUITS.find(d => d.id === s.track) || DEFAULT_TRACK; return new TrackData(def);
}

trackKey() { return this.td.name.replace(/\W+/g, '_'); }

placeCar(idx, off, speed) {
const td = this.td, p = td.pointAt(idx, off), t = td.t[idx];
const yaw = Math.atan2(t[0], t[1]) * 180 / Math.PI;
const rb = this.phys.rigidbody;
const hh = td.h ? td.h[idx] : 0; const hn = td.h ? td.h[td.idx(idx + 2)] - td.h[idx] : 0; rb.teleport(new pc.Vec3(p[0], hh + 0.3, p[1]), new pc.Vec3(-Math.atan2(hn, 2 * td.ds) * 180 / Math.PI, yaw, 0));
rb.linearVelocity = new pc.Vec3(t[0] * speed, 0, t[1] * speed);
rb.angularVelocity = pc.Vec3.ZERO;
this.pIdx = idx; this.prevIdx = idx; this._pv = null; this._hit = null;
this.gear = 1; while (this.gear < 8 && speed > GEAR_VTOP[this.gear] * 0.95) this.gear++;
this.steer = 0; this.veh.steering = 0;
}

setCompoundVisual() { const c = COMPOUNDS[this.compound].color; for (const w of this.wheelVis) { w.ringMat.diffuse.set(c[0], c[1], c[2]); w.ringMat.update(); } const g = this.ghost; }

// ------------------------------------------------------------ input
onKey(e, down) {
const k = e.key.toLowerCase(); this.keys[k] = down;
if (['arrowup', 'arrowdown', 'arrowleft', 'arrowright', ' '].includes(k) && this.state !== 'menu') e.preventDefault();
if (!down || e.repeat) return;
if (k === 'n') { this.setSound(null, !this.settings.muted); if (this.state !== 'menu') this.hud.flash(this.settings.muted ? 'SOUND OFF (N)' : 'SOUND ON (N)'); }
if (this.state === 'menu') return;
if (this.crashMenu) { if (k === 'backspace') this.crashChoice('flashback'); if (k === 'r') this.crashChoice('recover'); if (k === 'enter') this.crashChoice('continue'); return; }
if (this.state === 'intro' && (k === 'enter' || k === ' ' || k === 'escape')) { this.introT = 99; return; }
if (k === 'escape' || k === 'p') { this.togglePause(); return; }
if (this.paused) return;
if (k === 'f' && CITY.on) { CITY.fly(this); return; }
if (k === 'c') { this.camMode = (this.camMode + 1) % this.camModes.length; this.camInit = false; this.hud.flash('CAMERA: ' + this.camModes[this.camMode].toUpperCase()); }
if (k === ' ') this.tryDRS();
if (k === 'q') { this.ersMode = (this.ersMode + 1) % 3; this.hud.flash('ERS: ' + this.ersModes[this.ersMode]); }
if (k === 'r') this.resetToTrack();
if (k === 'backspace') this.flashback();
if (k === 't') { this.settings.line = !this.settings.line; this.scene.root.racingLine.enabled = this.settings.line; this.hud.flash('RACING LINE ' + (this.settings.line ? 'ON' : 'OFF')); }
if (k === 'g') { this.showGhost = this.showGhost === false; this.settings.ghostOn = this.showGhost; this.hud.flash('GHOST ' + (this.showGhost ? 'ON' : 'OFF')); }
if (k === 'x') { this.settings.autoGear = false; if (this.gear < 8) { this.gear++; this.shiftT = 0.05; } }
if (k === 'z') { this.settings.autoGear = false; if (this.gear > 1) { this.gear--; this.shiftT = 0.05; } }
if (k === 'm') { this.settings.autoGear = !this.settings.autoGear; this.hud.flash('GEARS: ' + (this.settings.autoGear ? 'AUTO' : 'MANUAL (Z / X)')); }
if (k === 'e') this.togglePitRequest();
if (this.pit.state === 'stopped' || this.hud.pitMenuOpen) { const c = { '1': 'S', '2': 'M', '3': 'H', '4': 'I', '5': 'W' }[k]; if (c) { this.pitPlan.compound = c; this.pit.next = c; this.hud.pitMenuT = 6; } }
}
readGamepad() {
const pads = navigator.getGamepads ? navigator.getGamepads() : []; let p = null; for (const x of pads) if (x && x.connected) { p = x; break; }
if (!p) return null;
const b = (i) => (p.buttons[i] ? p.buttons[i].value : 0), pressed = (i) => !!(p.buttons[i] && p.buttons[i].pressed);
const prev = this._gpPrev || []; const edge = (i) => pressed(i) && !prev[i];
if (this.crashMenu) { if (edge(1)) this.crashChoice('flashback'); if (edge(8)) this.crashChoice('recover'); if (edge(0)) this.crashChoice('continue'); this._gpPrev = p.buttons.map(x => x.pressed); return null; }
if (edge(9)) this.togglePause();
if (!this.paused) {
if (edge(0)) this.tryDRS();
if (edge(3)) { this.camMode = (this.camMode + 1) % this.camModes.length; this.camInit = false; }
if (edge(2)) { this.ersMode = (this.ersMode + 1) % 3; this.hud.flash('ERS: ' + this.ersModes[this.ersMode]); }
if (edge(13) && this.pit.state !== 'stopped') this.flashback();
if (edge(12) && this.pit.state !== 'stopped') this.togglePitRequest();
if (edge(8)) this.resetToTrack();
if (edge(5) && this.gear < 8) { this.settings.autoGear = false; this.gear++; this.shiftT = 0.05; }
if (edge(4) && this.gear > 1) { this.settings.autoGear = false; this.gear--; this.shiftT = 0.05; }
if (this.pit.state === 'stopped') { if (edge(14)) this.pit.next = 'S'; if (edge(12)) this.pit.next = 'M'; if (edge(15)) this.pit.next = 'H'; }
}
this._gpPrev = p.buttons.map(x => x.pressed);
this.lookBackPad = pressed(10);
let st = -(p.axes[0] || 0); st = Math.sign(st) * Math.pow(Math.max(0, Math.abs(st) - 0.06) / 0.94, 1.4);
return { thr: b(7), brk: Math.max(b(6), b(1)), steer: st };
}
applyProfile() {
const P = PROFILE; const base = TEAMS.find(t => t.short === P.team) || TEAMS[0];
const team = Object.assign({}, base, { num: P.num, driver: 'YOU' }); this.playerTeam = team;
if (this.model) this.model.destroy();
this.model = buildCarModel(this.app, team, { helmet: hexToRgb(P.h1), helmet2: hexToRgb(P.h2) }); this.phys.addChild(this.model);
for (let i = 0; i < 4; i++) { if (this.wheelVis[i]) this.wheelVis[i].destroy(); const W = WHEELS[i]; const we = this.phys.findByName(W.name); const wv = buildWheel(this.app, W.r, W.w, team, W.x > 0); we.addChild(wv); this.wheelVis[i] = wv; }
if (this.compound) this.setCompoundVisual();
if (this.broken) { this.model.frontWing.enabled = !this.broken.fw; }
}
updateDriverPreview() {
clearTimeout(this._dpT); this._dpT = setTimeout(() => {
if (this.driverEnt) { if (this.driverEnt.helmetTex) this.driverEnt.helmetTex.destroy(); this.driverEnt.destroy(); this.driverEnt = null; }
if (!this.creatorOpen || !this.td) { if (this.studio) this.studio.enabled = false; return; }
const B = this.td.bounds; const sx = B.minx + 60, sz = B.minz + 60, sy = 300;
if (!this.studio) {
const st = new pc.Entity('Studio'); const mb = new MB();
for (let k = 0; k < 48; k++) { const a0 = k / 48 * Math.PI * 2, a1 = (k + 1) / 48 * Math.PI * 2; mb.tri([0, 0, 0], [Math.sin(a1) * 3.2, 0, Math.cos(a1) * 3.2], [Math.sin(a0) * 3.2, 0, Math.cos(a0) * 3.2], [34, 35, 40]); mb.quad([Math.sin(a0) * 3.2, -0.25, Math.cos(a0) * 3.2], [Math.sin(a1) * 3.2, -0.25, Math.cos(a1) * 3.2], [Math.sin(a1) * 3.2, 0, Math.cos(a1) * 3.2], [Math.sin(a0) * 3.2, 0, Math.cos(a0) * 3.2], [226, 98, 43]); }
for (let k = 0; k < 40; k++) { const a0 = Math.PI * 0.5 + k / 40 * Math.PI, a1 = Math.PI * 0.5 + (k + 1) / 40 * Math.PI, R2 = 9; mb.quad([Math.sin(a0) * R2, -1, Math.cos(a0) * R2], [Math.sin(a1) * R2, -1, Math.cos(a1) * R2], [Math.sin(a1) * R2, 7, Math.cos(a1) * R2], [Math.sin(a0) * R2, 7, Math.cos(a0) * R2], [18, 19, 24]); mb.quad([Math.sin(a0) * (R2 - 0.05), 2.2, Math.cos(a0) * (R2 - 0.05)], [Math.sin(a1) * (R2 - 0.05), 2.2, Math.cos(a1) * (R2 - 0.05)], [Math.sin(a1) * (R2 - 0.05), 2.32, Math.cos(a1) * (R2 - 0.05)], [Math.sin(a0) * (R2 - 0.05), 2.32, Math.cos(a0) * (R2 - 0.05)], [226, 98, 43]); }
mb.quad([-12, -1, -12], [12, -1, -12], [12, -1, 12], [-12, -1, 12], [22, 23, 28]);
st.addChild(meshEntity(this.app, 'studio', mb, makeMaterial({ gloss: 0.7 }), { receiveShadows: true })); this.app.root.addChild(st); this.studio = st;
}
this.studio.enabled = true; this.studio.setPosition(sx, sy, sz);
const e = buildDriverModel(this.app, PROFILE); this.app.root.addChild(e); e.setPosition(sx, sy, sz);
this.driverFace = 0; e.setEulerAngles(0, 0, 0); this.driverEnt = e;
}, 50);
}
startVSC(who) {
if (this.sc && this.sc.on) return;
if (Math.random() < 0.6 && deploySC(this, who)) return;
if (this.settings.mode !== 'race' || this.state !== 'go' || this.vsc || this.finished) return;
this.vsc = { t: 22, over: 0, pen: false }; this.hud.flash('VIRTUAL SAFETY CAR' + (who ? ' - ' + who + ' crashed' : ''), 3); Voice.say('Virtual safety car. Keep the delta positive.', true);
}
updateExtras(dt) {
try { updateFlags(this, dt); } catch (e) { }
try { updateSC(this, dt); } catch (e) { console.warn('sc', e); }
Voice.on = this.settings.voice !== false; const race = this.settings.mode === 'race';
if (this.lapsDone !== this._vLap) {
const prev = this._vLap; this._vLap = this.lapsDone;
if (prev != null && this.lapsDone >= 1 && this.lastLap && !this.finished) { let m = 'Lap time ' + sayTime(this.lastLap); if (race) { const k = this.standings().findIndex(x => x.car.isPlayer); m += '. P' + (k + 1) + '.'; if (this.lapsDone === this.settings.laps - 1) m += ' Last lap. Push now.'; } Voice.say(m); }
}
if (this.finished && !this._vFin) { this._vFin = true; if (race && !this.dnf) { const k = this.standings().findIndex(x => x.car.isPlayer); Voice.say(k === 0 ? 'Get in there! P1. You won the race!' : k < 3 ? 'Great job. P' + (k + 1) + '. That is a podium!' : 'Chequered flag. P' + (k + 1) + '. Good effort.', true); } }
if (race && this.state === 'go' && !this.finished) {
const st = this.standings(); const k = st.findIndex(x => x.car.isPlayer) + 1;
if (this._pos != null && k !== this._pos && this.time - (this._posT || 0) > 2.5) { this._posT = this.time; if (k < this._pos) lowerThird(this.hud, 'OVERTAKE', playerFull() + ' moves up to <b>P' + k + '</b>', '#2ee66b'); else lowerThird(this.hud, 'POSITION LOST', playerFull() + ' drops to P' + k, '#ff5050'); }
this._pos = k;
this._battleT -= dt; if (this._battleT <= 0) { this._battleT = 14; if (k > 1) { const ahead = st[k - 2]; const gp = this.gapBetween(ahead.id, st[k - 1].id); if (gp != null && gp > 0 && gp < 1.0) lowerThird(this.hud, 'BATTLE FOR P' + (k - 1), playerFull() + ' vs ' + ahead.car.name + ' &middot; gap ' + gp.toFixed(1) + 's', '#e10600', 4); } }
if (this.lapsDone === this.settings.laps - 1 && !this._ltFinal) { this._ltFinal = true; lowerThird(this.hud, 'FINAL LAP', gpOf(this)[0], '#ffffff', 3); }
const lt = this.lapTimes[this.lapTimes.length - 1]; if (lt && lt !== this._ltLast) { this._ltLast = lt; if (lt.valid && (!this.raceFL || lt.t < this.raceFL)) { this.raceFL = lt.t; if (this.lapTimes.length > 1) lowerThird(this.hud, 'FASTEST LAP', playerFull() + ' &middot; ' + fmtTime(lt.t), '#a020f0', 4); } }
}
if (race && this.finished && !this._ltFin && !this.dnf) { this._ltFin = true; const st = this.standings(); const w = st[0].car; lowerThird(this.hud, 'CHEQUERED FLAG', (w.isPlayer ? playerFull() : w.name) + ' wins the ' + gpOf(this)[0] + '!', '#ffffff', 5); }
const hud = this.hud; if (!hud.vscEl) { const d = document.createElement('div'); d.style.cssText = 'position:absolute;left:50%;top:4.4em;transform:translateX(-50%);background:#ffd400;color:#111;font-weight:900;padding:.35em 1.2em;border-radius:.4em;letter-spacing:.08em;display:none;font-size:1.1em;box-shadow:0 2px 10px rgba(0,0,0,.4)'; hud.root.appendChild(d); hud.vscEl = d; }
const el = hud.vscEl;
if (this.vsc) {
this.vsc.t -= dt; const vt = this.td.vIdeal[this.td.idx(this.pIdx + 3)] * 0.62; const over = Math.abs(this.v) > vt + 1.5;
this.vsc.over = over ? this.vsc.over + dt : Math.max(0, this.vsc.over - dt);
if (this.vsc.over > 4 && !this.vsc.pen) { this.vsc.pen = true; this.penalty += 5; this.hud.flash('VSC SPEEDING: +5s PENALTY', 3); }
el.style.display = 'block'; el.innerHTML = 'VIRTUAL SAFETY CAR' + (this.vsc.t < 4 ? ' ENDING' : '') + ' &middot; <span style="color:' + (over ? '#c00' : '#070') + '">' + (over ? 'SLOW DOWN' : 'DELTA OK') + '</span>';
if (this.vsc.t <= 0) { this.vsc = null; el.style.display = 'none'; this.hud.flash('GREEN FLAG', 2); Voice.say('Green flag, green flag. Go go go!', true); }
} else el.style.display = 'none';
if (this.rainAt != null && this.state === 'go' && this.time - (this.raceStart || 0) > this.rainAt) {
this.rainAt = null; this.weather = Object.assign({}, this.weather, { cond: 'rain' }); applyEnvironment(this, this.weather);
this.hud.flash('RAIN IS FALLING - TRACK IS WET', 3); Voice.say('Rain is here. The track is getting wet. Box for inters this lap.', true); this.engineerT = 2;
}
}
setSound(vol, muted) {
const s = this.settings; if (vol != null) s.volume = clamp(Math.round(vol), 0, 100); if (muted != null) s.muted = muted;
this.audio.setVolume(s.volume == null ? 80 : s.volume, !!s.muted); Voice.vol = (s.volume == null ? 80 : s.volume) / 100; Voice.muted = !!s.muted; if (s.muted && window.speechSynthesis) speechSynthesis.cancel();
try { localStorage.setItem('f1racer.settings', JSON.stringify(s)); } catch (e) { } if (this.hud && this.hud.updateSoundBtn) this.hud.updateSoundBtn();
}
updateIntro(dt) {
const td = this.td, cam = this.cam, el = bcEl(this.hud); this.introT += dt; const t = this.introT;
const shot = t < 5 ? 0 : t < 10 ? 1 : t < 13 ? 2 : 3; cam.camera.nearClip = shot === 0 ? 4 : 0.1;
if (shot !== this.introShot) {
this.introShot = shot;
if (shot === 0) { el.innerHTML = titleHtml(this) + '<button class="skip" id="f1skip">Skip intro &#9654; (Enter)</button>'; Voice.say('Welcome to the ' + gpOf(this)[0] + '.', true); }
if (shot === 1) el.innerHTML = gridHtml(this) + '<button class="skip" id="f1skip">Skip intro &#9654; (Enter)</button>';
if (shot === 2) { el.innerHTML = playerCardHtml(this) + '<button class="skip" id="f1skip">Skip intro &#9654; (Enter)</button>'; Voice.say('Radio check. Good luck out there.', true); }
const sk = el.querySelector('#f1skip'); if (sk) sk.onclick = () => { this.introT = 99; };
if (shot === 3) { el.innerHTML = ''; this.state = 'grid'; this.lightsT = 0; this.hud.setGameHud(true); this.hud.onSessionStart(); this.camInit = false; return; }
}
const B = td.bounds, cx = (B.minx + B.maxx) / 2, cz = (B.minz + B.maxz) / 2, R0 = Math.hypot(B.maxx - B.minx, B.maxz - B.minz) / 2 - 450;
if (shot === 0) { const a = 0.6 + t * 0.06; cam.setPosition(cx + Math.cos(a) * R0 * 0.85, R0 * 0.38 + 90, cz + Math.sin(a) * R0 * 0.85); cam.lookAt(cx, hAt(cx, cz), cz); cam.camera.fov = 50; }
else if (shot === 1) {
const f = (t - 5) / 5; const i = td.idx(td.grid[0].idx + 6 - Math.round(f * 110 / td.ds)); const side = td.pitSide * -1; const p = td.pointAt(i, side * (td.hw + 3)); const q = td.pointAt(td.idx(i - Math.round(8 / td.ds)), 0);
cam.setPosition(p[0], 1.7 + hAt(p[0], p[1]), p[1]); cam.lookAt(q[0], 0.6 + hAt(q[0], q[1]), q[1]); cam.camera.fov = 48;
} else if (shot === 2) {
const f = (t - 10) / 3; const cp = this.phys.getPosition(), fw = this.phys.forward; const fx = -fw.x, fz = -fw.z; const rx = fz, rz = -fx;
const a = -0.6 + f * 1.1; const d = 3.6 - f * 0.6; cam.setPosition(cp.x + (fx * Math.cos(a) + rx * Math.sin(a)) * d, cp.y + 0.75, cp.z + (fz * Math.cos(a) + rz * Math.sin(a)) * d); cam.lookAt(cp.x, cp.y + 0.55, cp.z); cam.camera.fov = 42;
}
}
rollWeather() {
const s = this.settings, th = CUR_THEME; const tod = s.tod && s.tod !== 'auto' ? s.tod : th.time;
const cond = s.weather && s.weather !== 'auto' ? s.weather : (Math.random() < th.rain ? 'rain' : Math.random() < 0.3 ? 'cloud' : 'sun');
this.weather = { tod, cond }; applyEnvironment(this, this.weather);
}
togglePitRequest() {
if (this.autoPit) return;
this.pitPlan.box = !this.pitPlan.box; this.hud.pitMenuOpen = true; this.hud.pitMenuT = 6;
this.hud.flash(this.pitPlan.box ? 'BOX THIS LAP - ' + COMPOUNDS[this.pitPlan.compound].name + 'S (1/2/3 to change)' : 'PIT STOP CANCELLED', 2);
this.audio.beep(this.pitPlan.box ? 5 : 1);
}
autoPitDrive() {
const td = this.td, i = this.pIdx, v = Math.abs(this.v); const p = this.phys.getPosition();
if (this.pit.state === 'stopped') return { thr: 0, brk: 1, steer: 0 };
const look = Math.round((7 + v * 0.45) / td.ds); const j = td.idx(i + look);
const dEntry = td.fwd(j, td.pitFrom) * td.ds; const pl = td.pitLat[j];
let lat; if (!isNaN(pl)) lat = pl; else if (this.autoPit === 'in' && dEntry < 260 && dEntry > 0) lat = td.pitSide * (td.hw - 1.5); else lat = clamp(td.rlo[j], -(td.hw - 2.1), td.hw - 2.1);
const tg = td.pointAt(j, lat); const f = this.phys.forward; const fx = -f.x, fz = -f.z; const dx = tg[0] - p.x, dz = tg[1] - p.z;
const alpha = -Math.atan2(fx * dz - fz * dx, fx * dx + fz * dz); const Ld = Math.max(6, look * td.ds); const delta = Math.atan(2 * 3.6 * Math.sin(alpha) / Ld);
const maxS = lerp(0.53, 0.065, Math.pow(clamp((v - 8) / 72, 0, 1), 0.6)); const steer = clamp(delta * 1.15 / maxS, -1, 1);
const inLane = !isNaN(td.pitLat[i]); let vt;
if (this.autoPit === 'in') {
const dBox = td.fwd(i, td.pitBox) * td.ds;
vt = (inLane || td.fwd(i, td.pitFrom) * td.ds < 140) ? Math.min(21.5, Math.sqrt(2 * 4.5 * Math.max(0, dBox - 0.3))) : (() => { let vb = 1e9; for (let j = 1; j < 70; j += 2) { const vj = td.vIdeal[td.idx(i + j)] * 0.78; vb = Math.min(vb, Math.sqrt(vj * vj + 2 * 7 * j * td.ds)); } return Math.max(7, vb); })();
if (dBox < 0.6 && inLane) vt = 0;
} else { let vb = 1e9; for (let j = 1; j < 70; j += 2) { const vj = td.vIdeal[td.idx(i + j)] * 0.78; vb = Math.min(vb, Math.sqrt(vj * vj + 2 * 7 * j * td.ds)); } vt = inLane ? 21.5 : Math.max(7, vb); }
let thr = 0, brk = 0; if (v < vt - 0.4) thr = 1; else if (v > vt + 0.6) brk = clamp((v - vt) / 3, 0.3, 1); else thr = 0.3;
return { thr, brk, steer };
}
key(...names) { for (const n of names) if (this.keys[n]) return true; return false; }

togglePause() { this.paused = !this.paused; if (this.paused) this.fx.allOff(); this.app.timeScale = this.paused ? 0 : 1; if (this.paused) this.hud.showPause(); else this.hud.hidePause(); this.audio.setPaused(this.paused); }

resetToTrack() {
const td = this.td; const i = this.pIdx; const lat = clamp(td.lateral(this.phys.getPosition().x, this.phys.getPosition().z, i), -td.hw + 2, td.hw - 2);
this.placeCar(i, lat, 0); this.lapValid = false; this.stuckT = 0; this.flipT = 0; this.hud.flash('CAR RESET - lap invalidated');
}

// ------------------------------------------------------------ player physics
initWheelInfo() {
const V = this.veh.vehicle; if (!V || this.wheelInfoDone) return;
for (let i = 0; i < V.getNumWheels(); i++) { const w = V.getWheelInfo(i); w.set_m_maxSuspensionForce(80000); w.set_m_maxSuspensionTravelCm(20); }
this.fixedStep = (this.app.systems.rigidbody && this.app.systems.rigidbody.fixedTimeStep) || 1 / 60;
const body = this.phys.rigidbody.body; if (body && body.setCcdMotionThreshold) { body.setCcdMotionThreshold(0.15); body.setCcdSweptSphereRadius(0.35); }
try { const si = this.app.systems.rigidbody.dynamicsWorld.getSolverInfo(); if (si.set_m_splitImpulse) si.set_m_splitImpulse(true); if (si.set_m_numIterations) si.set_m_numIterations(20); } catch (e) { }
this.wheelInfoDone = true;
}

updatePlayer(dt) {
const V = this.veh.vehicle; if (!V) return; this.initWheelInfo();
const td = this.td, ph = this.phys, rb = ph.rigidbody;
const fwd = this._f || (this._f = new pc.Vec3()); fwd.copy(ph.forward).mulScalar(-1);
const up = ph.up; const lv0 = rb.linearVelocity; if (lv0.y > 5) { lv0.y = 5; rb.linearVelocity = lv0; } const av0 = rb.angularVelocity; if (av0.length() > 9) { av0.mulScalar(9 / av0.length()); rb.angularVelocity = av0; }
const lv = rb.linearVelocity; const v = lv.dot(fwd); const spd = lv.length(); this.v = v; this.spd = spd;
if (this._pv) { const dvv = this._dvv || (this._dvv = new pc.Vec3()); dvv.sub2(lv, this._pv); let dvm; if (this._hit && this._hit.n) { const hn = this._hit.n; const along = Math.abs(fwd.x * hn.x + fwd.z * hn.z); const dn = dvv.x * hn.x + dvv.z * hn.z, tx = dvv.x - dn * hn.x, tz = dvv.z - dn * hn.z; dvm = Math.max(0, Math.abs(dn) - 50 * dt * along - 2 * dt) + 0.3 * Math.max(0, Math.hypot(tx, tz) - 45 * dt); } else dvm = Math.max(0, dvv.length() - 62 * dt); const h = this._hit; if (h) { if (h.pending) { h.dv += dvm; h.pending = false; h.last = this.time; } if (this.time - h.t0 > 0.1 || this.time - h.last > 0.05) { this._hit = null; this.applyImpact(h); } } } else this._hit = null;
(this._pv || (this._pv = new pc.Vec3())).copy(lv);
const pos = ph.getPosition();
this.prevIdx = this.pIdx; this.pIdx = td.nearest(pos.x, pos.z, this.pIdx, 40); this.lat = td.lateral(pos.x, pos.z, this.pIdx);
// wheel surfaces
let off = 0; const surf = [];
for (let i = 0; i < 4; i++) {
const wp = this.wheelVis[i].parent.getPosition(); const wi = td.nearest(wp.x, wp.z, this.pIdx, 6); const wl = td.lateral(wp.x, wp.z, wi);
const s = surfaceAt(td, wi, wl); surf.push(s); if (Math.abs(wl) > td.hw + 0.15 && s !== 'pit') off++;
}
this.surf = surf; this.wheelsOff = off;
const inPit = surfaceAt(td, this.pIdx, this.lat) === 'pit'; this.inPit = inPit;

// ---- input ----
const canDrive = this.state === 'running' || this.state === 'go' || this.state === 'finished';
let thrIn = this.key('w', 'arrowup') ? 1 : 0, brkIn = this.key('s', 'arrowdown', 'b') ? 1 : 0;
let stIn = (this.key('a', 'arrowleft') ? 1 : 0) - (this.key('d', 'arrowright') ? 1 : 0);
let analog = false;
if (this.settings.steer === 'mouse' && stIn === 0) {
let m = -(this.mouseX - 0.5) / (0.36 / (this.settings.mouseSens || 1)); m = clamp(m, -1, 1);
const dz = 0.03; m = Math.abs(m) < dz ? 0 : Math.sign(m) * Math.pow((Math.abs(m) - dz) / (1 - dz), 1.25);
stIn = m; this.mouseSteer = m; analog = true;
}
const gp = this.readGamepad();
if (gp) { if (gp.thr > 0.02 || gp.brk > 0.02 || Math.abs(gp.steer) > 0.1) analog = true; thrIn = Math.max(thrIn, gp.thr); brkIn = Math.max(brkIn, gp.brk); if (Math.abs(gp.steer) > 0.1) stIn = gp.steer; }
if (this.inputOverride) { const o = this.inputOverride(this, dt); thrIn = o.thr; brkIn = o.brk; stIn = o.steer; analog = true; }
if (this.autoPit) { const o = this.autoPitDrive(); thrIn = o.thr; brkIn = o.brk; stIn = o.steer; analog = true; }
if (this.pit.state === 'stopped') { thrIn = 0; brkIn = 1; stIn = 0; }
this.thr += clamp(thrIn - this.thr, -dt * 10, dt * (analog ? 20 : 5));
this.brk += clamp(brkIn - this.brk, -dt * 10, dt * (analog ? 20 : 7));
const av = Math.abs(v);
const maxS = lerp(0.5, 0.05, Math.pow(clamp((av - 6) / 66, 0, 1), 0.55)); // real F1 steering: lots of lock in hairpins, only a few degrees at speed
const tgt = stIn * maxS; const rate = (stIn === 0 ? 2.4 : 1.0) * Math.max(maxS, 0.12) * (analog ? 4 : 1);
this.steer += clamp(tgt - this.steer, -rate * dt * 4, rate * dt * 4);

// ---- gearbox ----
if (this.shiftT > 0) this.shiftT -= dt;
const rpmRaw = 12500 * av / GEAR_VTOP[this.gear];
if (this.settings.autoGear && this.shiftT <= 0) {
if (rpmRaw > 12200 && this.gear < 8) { this.gear++; this.shiftT = 0.06; }
else if (this.gear > 1 && 12500 * av / GEAR_VTOP[this.gear - 1] < 10600) { this.gear--; this.shiftT = 0.04; }
}
const launch = !canDrive || (av < 3 && this.gear === 1);
let rpm = Math.max(4200, 12500 * av / GEAR_VTOP[this.gear]);
if (launch) rpm = Math.max(rpm, 4200 + this.thr * 6800);
this.rpm = lerp(this.rpm, Math.min(rpm, 12900), 1 - Math.exp(-dt * 18));
if (this.rpm > 12700 && !this.settings.autoGear) this.thr = Math.min(this.thr, 0.3); // limiter

// ---- aero ----
const B = this.broken; const wheelsLost = B.w.filter(x => x).length;
const ClA = CAR.ClA * (1 - this.wingDamage * 0.3) * (this.drsOpen ? 0.9 : 1) * (B.fw ? 0.62 : 1) * (B.rw ? 0.55 : 1);
const CdA = CAR.CdA * (this.drsOpen ? 0.8 : 1) * (1 + this.wingDamage * 0.1) * (B.rw ? 0.85 : 1);
let draft = 1; if (this.ai && this.ai.length && av > 25) { const myP = this.playerProgress; for (const a of this.ai) { let d = (a.progress - myP) * td.ds; if (d < -td.length / 2) d += td.length; if (d > 3 && d < 35 && Math.abs(a.lat - this.lat) < 2.0) draft = Math.min(draft, 1 - 0.3 * (1 - d / 35)); } }
this.draft = draft;
const df = 0.5 * RHO * ClA * v * v, drag = 0.5 * RHO * CdA * draft * v * v; this.df = df;
const tmp = this._t || (this._t = new pc.Vec3());
tmp.copy(up).mulScalar(-df); rb.applyForce(tmp);
if (spd > 0.5) { tmp.copy(lv).normalize().mulScalar(-drag); rb.applyForce(tmp); }
// off-track rolling drag
let extra = wheelsLost * 0.9; for (const s of surf) { if (s === 'grass') extra += 0.10; if (s === 'gravel') extra += 0.55; }
if (extra > 0 && spd > 0.5) { tmp.copy(lv).normalize().mulScalar(-extra * CAR.mass * G / 4 * Math.min(1, spd / 3)); rb.applyForce(tmp); }

// ---- tyres: grip per wheel ----
const comp = COMPOUNDS[this.compound]; const wet = this.wetness || 0; this.gripW = wet ? (comp.wet ? (this.compound === 'I' ? 0.9 : 0.87) : 0.62) : (comp.wet ? (this.compound === 'I' ? 0.9 : 0.84) : 1); let slipSum = 0; const avz = rb.angularVelocity.y; const ay = Math.abs(avz * v);
for (let i = 0; i < 4; i++) {
const W = V.getWheelInfo(i); const ty = this.tyres[i];
const skid = W.get_m_skidInfo ? W.get_m_skidInfo() : 1; const slip = clamp(1 - skid, 0, 1); slipSum += slip;
const sf = { road: 1, pit: 1, curb: 0.93, grass: 0.55, gravel: 0.42 }[surf[i]];
const wearF = 1 - 0.22 * Math.pow(ty.wear, 1.6);
const tempF = 1 - Math.min(0.16, Math.abs(ty.temp - 100) * 0.0028);
const dmgF = B.w[i] ? 0.12 : (WHEELS[i].front ? (B.fw ? 0.72 : 1) : (B.rw ? 0.82 : 1));
const mu = CAR.muLat * comp.grip * wearF * tempF * sf * dmgF * this.gripW;
W.set_m_frictionSlip(mu);
// wear + temperature
const heat = av * 0.11 + ay * 0.32 + slip * 70 + this.brk * (WHEELS[i].front ? 10 : 5);
ty.temp += dt * (heat - (ty.temp - 52) * 0.21);
ty.wear = Math.min(1, ty.wear + dt * comp.wear * (0.00034 * av / 70 + 0.010 * slip + 0.000025 * ay) * (surf[i] === 'gravel' ? 3 : 1));
this.tyreGrip = (this.tyreGrip || 0) * 0 + wearF * tempF;
}
this.slip = slipSum / 4;
// weight transfer: braking loads the fronts and lightens the rears (a nervous rear on turn-in), throttle does the opposite
{ const aL = this._vPrev != null ? clamp((v - this._vPrev) / Math.max(dt, 1e-3), -60, 30) : 0; this._vPrev = v; this.aLong = lerp(this.aLong || 0, aL, 1 - Math.exp(-dt * 8));
const wtF = clamp(1 - this.aLong * 0.006, 0.8, 1.25), wtR = clamp(1 + this.aLong * 0.006, 0.78, 1.2), SU = this.susp || [0, 0, 0, 0]; let fSk = 0;
for (let i = 0; i < 4; i++) { const W = V.getWheelInfo(i); const sk = W.get_m_skidInfo ? W.get_m_skidInfo() : 1; if (WHEELS[i].front) fSk += sk / 2; W.set_m_frictionSlip(W.get_m_frictionSlip() * (WHEELS[i].front ? wtF : wtR) * (1 - 0.35 * SU[i])); }
if (fSk < 0.55 && av > 15) for (let i = 0; i < 4; i++) if (WHEELS[i].front) { const W = V.getWheelInfo(i); W.set_m_frictionSlip(W.get_m_frictionSlip() * 0.85); } } // pushed past the limit: the front tyres wash out (understeer)

// ---- ERS ----
const ersDeploy = [0, 90000, 120000][this.ersMode];
let Pers = 0;
if (this.thr > 0.9 && av > 12 && this.battery > 0 && canDrive) { Pers = ersDeploy; this.battery = Math.max(0, this.battery - Pers * dt); }
if (this.brk > 0.1 && av > 8) this.battery = Math.min(4e6, this.battery + 120000 * this.brk * dt);
if (this.ersMode === 0 && this.thr > 0.2) this.battery = Math.min(4e6, this.battery + 45000 * dt);
this.Pers = Pers;
const harvesting = (this.brk > 0.1 && av > 8) || (this.ersMode === 0 && this.thr > 0.2);
const on = harvesting ? (Math.floor(this.time * 4) % 2 === 0) : true; if (on !== this._rlOn) { this._rlOn = on; this.model.rainLight.emissive.set(on ? 1 : 0.08, 0, 0); this.model.rainLight.update(); }

// ---- DRS ----
const inZone = td.fwd(td.drsStart, this.pIdx) <= td.fwd(td.drsStart, td.drsEnd);
this.drsZone = inZone;
if (this.drsOpen && (!inZone || this.brk > 0.1)) this.drsOpen = false;
this.drsAngle = lerp(this.drsAngle, this.drsOpen ? 1 : 0, 1 - Math.exp(-dt * 14));
this.model.flap.setLocalEulerAngles(-this.drsAngle * 50, 0, 0);

// ---- engine force ----
const pf = this.rpm < 11000 ? 0.6 + 0.4 * clamp((this.rpm - 5000) / 6000, 0, 1) : 1 - (this.rpm - 11000) * 0.00003;
let Fdrive = this.thr * (690000 * pf + Pers) / Math.max(av, 4);
Fdrive = Math.min(Fdrive, 24000);
const Nrear = (CAR.mass * G + df) * 0.56;
const tracCap = CAR.muLong * comp.grip * Nrear * 0.97 * (surf[2] === 'grass' || surf[3] === 'grass' ? 0.6 : 1);
this.wheelspin = 0;
if (this.settings.tc) Fdrive = Math.min(Fdrive, tracCap);
else if (Fdrive > tracCap * 1.05) { this.wheelspin = Fdrive / tracCap - 1; for (const k of [2, 3]) { const W = V.getWheelInfo(k); W.set_m_frictionSlip(W.get_m_frictionSlip() / (1 + Math.min(1, this.wheelspin) * 0.3)); } Fdrive = Math.min(Fdrive, tracCap * 1.12); if (av > 3) rb.applyTorque(new pc.Vec3(0, (this.steer >= 0 ? 1 : -1) * Math.min(1, this.wheelspin) * 900, 0)); this.rpm = Math.min(12900, this.rpm + this.wheelspin * 900); }
if (this.shiftT > 0) Fdrive *= 0.3;
if (inPit && v > 22.2) Fdrive = 0; // pit limiter 80 km/h
if (B.w.some(x => x)) Fdrive = 0; // no driving on three wheels
let Fbrake = 0;
const Ntot = CAR.mass * G + df;
const bLim = Math.min(36000, CAR.muBrake * Ntot * (this.gripW || 1) * comp.grip); this.lockup = false;
if (this.brk > 0.01) { Fbrake = this.brk * bLim * (this.settings.abs ? 0.96 : 1);
if (!this.settings.abs && this.brk > 0.9 && av > 10) { this.lockup = true; Fbrake = bLim * 0.85; for (let i = 0; i < 4; i++) if (WHEELS[i].front) { const W = V.getWheelInfo(i); W.set_m_frictionSlip(W.get_m_frictionSlip() * 0.3); this.tyres[i].wear = Math.min(1, this.tyres[i].wear + dt * 0.004); } } } // locked fronts: no steering, flat spots
if (inPit && v > 22.8) Fbrake = Math.max(Fbrake, 6000);
let reverse = false;
if (brkIn && !thrIn && canDrive && (av < 1.0 || v < -0.3) && !this.autoPit) { reverse = true; }
if (!canDrive) { Fdrive = 0; Fbrake = 20000; }
if (this.pit.state === 'stopped') { Fdrive = 0; Fbrake = 30000; }
if (reverse && (v < 0.3)) { Fdrive = v > -8.5 ? -9000 * this.brk : 0; Fbrake = 0; }
else if (v < -0.3 && thrIn) { Fbrake = 8000; }
const engBrake = this.thr < 0.05 && av > 3 ? 1400 : 0;
const step = this.fixedStep || 1 / 60;
const fb = Fbrake * 0.57 / 2, rbF = (Fbrake * 0.43 + engBrake) / 2;
V.setBrake(fb * step, 0); V.setBrake(fb * step, 1);
this.veh.brakingForce = rbF * step;
this.veh.engineForce = Fdrive / 2;
{ const SU = this.susp || [0, 0, 0, 0]; this.veh.steering = this.steer + (SU[1] - SU[0]) * 0.03; } // bent suspension pulls to one side
this.Fdrive = Fdrive;

// ---- skid marks ----
for (let i = 0; i < 4; i++) {
const W = V.getWheelInfo(i); const skid = W.get_m_skidInfo ? W.get_m_skidInfo() : 1; const wp = this.wheelVis[i].parent.getPosition();
this.skid.feed(i, wp, (1 - skid) > 0.45 || (this.brk > 0.9 && !this.settings.abs && av > 5 && i < 2), surf[i]);
}
}

onContact(r) {
if (!this.td || this.state === 'menu' || this.paused || this.crashMenu) return;
const other = r.other; if (!other) return;
if (other.name === 'Ground Collision' || other.name === 'debris') return;
let best = -1, cp = null, cn = null; for (const c of r.contacts) { if (c.impulse > best) { best = c.impulse; cp = c.point; cn = c.normal; } }
if (!cp) return;
let h = this._hit; if (!h) h = this._hit = { t0: this.time, last: this.time, dv: 0, imp: -1, cp: new pc.Vec3(), other, tyre: false };
if (best > h.imp) { h.imp = best; h.cp.copy(cp); h.other = other; h.tyre = !!other.tyreWall; if (cn) { h.n = (h.n || new pc.Vec3()).set(cn.x, 0, cn.z); if (h.n.length() > 1e-3) h.n.normalize(); else h.n = null; } }
h.pending = true;
}
// damage comes from how hard the car's speed changed in the hit (consistent at any frame rate)
applyImpact(h) {
const other = h.other, cp = h.cp; let dv = h.dv * (h.tyre ? 0.72 : 1); if (other && other.aiRef) dv *= 0.85;
if (dv < 1.2) return;
if (this.time - (this._lastHit || -9) < 0.25 && dv < (this._lastDv || 0) * 1.4) return; this._lastHit = this.time; this._lastDv = dv;
this.impactLog.push(+dv.toFixed(1)); if (this.impactLog.length > 30) this.impactLog.shift();
const inv = this._inv || (this._inv = new pc.Mat4()); inv.copy(this.phys.getWorldTransform()).invert();
const lp = inv.transformPoint(cp, new pc.Vec3()); const front = lp.z > 1.0, rear = lp.z < -1.3, lx = lp.x;
const k = clamp(dv / 18, 0, 1); this.audio.thud(Math.max(0.15, k)); this.fx.burst(cp, k); this.shakeT = Math.min(0.6, dv / 28);
if (dv < 3) return; // a scrape: sparks and a thump, no damage
// graded damage, same hit = same result: 3-9 wing damage, 9+ wing off, 8-16 bent suspension on that corner, 16+ wheel torn off, 24+ wrecked
const vel = this.phys.rigidbody.linearVelocity.clone(); const wi = (lp.z >= 0 ? 0 : 2) + (lx >= 0 ? 0 : 1); const corner = Math.abs(lx) > 0.35;
this.wingDamage = clamp(this.wingDamage + clamp((dv - 3) * 0.05, 0, 0.5) * (front ? 1 : 0.35), 0, 1); this.recentHitT = this.time;
if (front && dv >= 9) this.breakPart('fw', vel); else if (rear && dv >= 10) this.breakPart('rw', vel);
if (!this.susp) this.susp = [0, 0, 0, 0];
if (dv >= 8 && (corner || !front)) { this.susp[wi] = clamp(this.susp[wi] + (dv - 6) / 10, 0, 1); }
if (dv >= 16 && (corner || dv >= 21)) this.breakPart('w' + wi, vel);
if (dv >= 27) { const wi2 = lp.z >= 0 ? (lx >= 0 ? 2 : 3) : (lx >= 0 ? 0 : 1); this.breakPart('w' + wi2, vel); }
if (this.model && this.model.frontWing && !this.broken.fw) { const fwE = this.model.frontWing; if (!this._fwBase) this._fwBase = fwE.getLocalEulerAngles().clone(); fwE.setLocalEulerAngles(this._fwBase.x + this.wingDamage * 9, this._fwBase.y, this._fwBase.z + (lx >= 0 ? 1 : -1) * this.wingDamage * 5); } // a damaged wing droops and twists before it falls off
if (dv >= 7) spawnChunks(this, cp, vel, this.playerTeam || TEAMS[0], Math.min(14, Math.round(dv / 1.8)));
if (other && other.aiRef && dv > 5) other.aiRef.crash(dv * 900, vel);
if (this.wingDamage >= 0.75 && !this.broken.fw) { this.breakPart('fw', vel); this.hud.flash('FRONT WING FELL OFF!', 2); }
const lost = this.broken.w.filter(x => x).length;
if (dv >= 24 || lost >= 2) this.bigCrash(lost >= 2 ? 'TERMINAL DAMAGE' : 'BIG CRASH');
else if (dv >= 6) this.hud.flash('DAMAGE! ' + this.damageText() + (this.susp && this.susp[wi] > 0.2 ? ' · SUSPENSION' : ''), 2);
}

damageText() {
const B = this.broken, out = [];
if (B.fw) out.push('front wing gone'); if (B.rw) out.push('rear wing gone');
const names = ['front-left', 'front-right', 'rear-left', 'rear-right']; B.w.forEach((x, i) => { if (x) out.push(names[i] + ' wheel off'); });
if (!out.length && this.wingDamage > 0.05) out.push('front wing ' + Math.round(this.wingDamage * 100) + '%');
return out.join(', ') || 'minor';
}

breakPart(key, vel, silent) {
const B = this.broken, m = this.model;
if (key === 'fw' && !B.fw) { if (!silent) spawnDebris(this, m.frontWing, vel, { mass: 9 }); m.frontWing.enabled = false; B.fw = true; }
if (key === 'rw' && !B.rw) { if (!silent) spawnDebris(this, m.rearWing, vel, { mass: 10 }); m.rearWing.enabled = false; B.rw = true; this.drsOpen = false; }
if (key[0] === 'w') {
const i = +key[1]; if (B.w[i]) return; B.w[i] = true;
const W = WHEELS[i]; if (!silent) spawnDebris(this, this.wheelVis[i], vel, { mass: 12, cyl: { r: W.r, w: W.w }, lift: 0.15 });
this.wheelVis[i].enabled = false;
const V = this.veh.vehicle; if (V) { const wi = V.getWheelInfo(i); wi.set_m_wheelsRadius(0.12); wi.set_m_suspensionRestLength1(0.04); }
if (!silent) this.bigCrash('WHEEL OFF');
}
}

repairAll() {
const B = this.broken; B.fw = false; B.rw = false; B.w = [false, false, false, false];
if (this.model) { this.model.frontWing.enabled = true; this.model.rearWing.enabled = true; }
(this.wheelVis || []).forEach(w => w.enabled = true);
const V = this.veh && this.veh.vehicle; if (V) for (let i = 0; i < 4; i++) { const wi = V.getWheelInfo(i); wi.set_m_wheelsRadius(WHEELS[i].r); wi.set_m_suspensionRestLength1(0.15); }
this.wingDamage = 0; this.susp = [0, 0, 0, 0]; if (this._fwBase && this.model && this.model.frontWing) this.model.frontWing.setLocalEulerAngles(this._fwBase);
}

clearDebris(after) {
this.debris = (this.debris || []).filter(d => { if (after == null || d.t > after) { d.e.destroy(); return false; } return true; });
}

crashStop(title) {
if (this.crashMenu || this.slowmo > 0) return;
this.crashTitle = title; this.openCrashMenu();
}

bigCrash(title) {
if (this.crashMenu || this.slowmo > 0) return;
this.slowmo = 1.3; this.crashTitle = title; this.app.timeScale = 0.3; this.shakeT = 0.8;
this.hud.flash(title + '!', 2);
}

crashChoice(c) {
if (!this.crashMenu) return;
const drivable = !this.broken.w.some(x => x) && this.phys.up.y > 0.5;
if (c === 'continue' && !drivable) return;
this.crashMenu = false; this.app.timeScale = 1; this.hud.hideCrash(); this.audio.setPaused(false); this.recentHitT = null; this.stuckT = 0;
if (c === 'flashback') this.flashback(true);
if (c === 'recover') { this.repairAll(); this.resetToTrack(); if (this.settings.mode === 'race') { this.penalty += 10; this.hud.flash('CAR REPAIRED: +10s PENALTY', 2.5); } }
if (c === 'restart') this.startSession();
if (c === 'retire') { this.dnf = true; this.finished = true; this.state = 'finished'; this.hud.showResults(); }
}

tryDRS() {
if (this.broken.rw) { this.hud.flash('DRS: no rear wing!'); return; }
if (this.drsZone && this.drsAllowed) { this.drsOpen = !this.drsOpen; }
else if (!this.drsZone) this.hud.flash('DRS: not in a DRS zone');
else this.hud.flash('DRS: not enabled (need < 1.0s gap at detection)');
}


// ------------------------------------------------------------ main loop
update(dt) {
this._cdt = (this._cdt || 0) + dt;
dt = Math.min(dt, 1 / 20);
if (this.state === 'menu') { this.idleCamera(dt); this.hud.update(dt); return; }
if (this.crashMenu) { this.readGamepad(); this.hud.update(1 / 60); return; }
if (this.paused) { this.readGamepad(); this.hud.update(1 / 60); return; }
if (this.slowmo > 0) { this.slowmo -= dt / Math.max(0.05, this.app.timeScale); if (this.slowmo <= 0) { this.slowmo = 0; this.openCrashMenu(); return; } }
if (this.state === 'intro') { this.updateIntro(dt); for (const a of this.ai) a.update(dt); this.hud.update(dt); if (this.heli) this.heli.update(dt, this.phys.getPosition(), new pc.Vec3(0, 0, 1)); this.audio.update(this, dt); return; }
const td = this.td;
// start sequence
if (this.state === 'grid') { this.lightsT += dt; if (this.lightsT > 1.5) { this.state = 'lights'; this.lightsT = 0; } }
if (this.state === 'lights') {
this.lightsT += dt; const on = Math.min(5, Math.floor(this.lightsT));
if (on !== this.lightsOn) { this.lightsOn = on; this.audio.beep(on); }
if (this.lightsT >= this.lightsOutAt) { this.state = 'go'; this.lightsOn = 0; this.hud.flash('LIGHTS OUT AND AWAY WE GO!', 2.5); this.raceStart = this.time; }
if (this.phys.getPosition().distance(this.gridPos) > 1.0 && !this.jumpStart) { this.jumpStart = true; this.penalty += 5; this.hud.flash('JUMP START: +5s PENALTY', 3); }
}
this.setStartLights(this.state === 'lights' ? this.lightsOn : 0);
if (this.state !== 'grid' && this.state !== 'lights') this.time += dt;

this.updatePlayer(dt);
this.skid.flush();
// flipped / stuck detection
const driving = this.state === 'go' || this.state === 'running' || this.state === 'finished';
if (driving && this.slowmo <= 0) {
if (this.phys.up.y < 0.3) { this.flipT += dt; if (this.flipT > 1.2) { this.flipT = 0; this.bigCrash('UPSIDE DOWN'); } } else this.flipT = 0;
if (Math.abs(this.v) < 2 && this.thr > 0.5 && this.pit.state !== 'stopped' && !this.inPit) { this.stuckT += dt; if (this.stuckT > 3) { this.stuckT = 0; this.crashStop('CAR STUCK'); } } else this.stuckT = 0;
const damaged = this.broken.fw || this.broken.rw || this.broken.w.some(x => x) || this.wingDamage > 0.15;
if (this.recentHitT != null && this.time - this.recentHitT < 3 && this.time - this.recentHitT > 0.6 && Math.abs(this.v) < 3 && damaged) { this.recentHitT = null; this.crashStop('CRASH'); }
}
// old debris fades away after 90s
if (this.debris.length && this.debris[0].t < this.time - 90) { this.debris.shift().e.destroy(); }
for (const a of this.ai) a.update(dt);
this.fx.update(dt); this.camRumble = (this.surf || []).some(s => s === 'curb' || s === 'grass' || s === 'gravel') && Math.abs(this.v) > 5 ? 1 : 0;
this.updateTiming(dt);
this.updatePit(dt);
this.updateExtras(dt);
this.updateCoach(dt);
this.updateGhost(dt);
this.recordSnapshot(dt);
{ const st = this.settings.mode === 'race' ? this.standings() : null; const lead = st && st[0] && !st[0].car.isPlayer && this.camModes[this.camMode] !== 'heli' ? st[0].car.model : this.phys; const f = lead.forward; this.heli.update(dt, lead.getPosition(), new pc.Vec3(lead === this.phys ? -f.x : -f.x, 0, lead === this.phys ? -f.z : -f.z)); }
if (this.camModes[this.camMode] !== 'heli' && this.heli && !this.heli.e.enabled) this.heli.e.enabled = true;
if (this.rain) this.rain.update(dt, this.cam.getPosition());
this.audio.update(this, dt);
this.hud.update(dt);
}

openCrashMenu() {
this.fx.allOff(); this.crashMenu = true; this.app.timeScale = 0; this.audio.setPaused(true);
const drivable = !this.broken.w.some(x => x) && this.phys.up.y > 0.5;
this.hud.showCrash(this.crashTitle || 'CRASH', this.damageText(), drivable);
}

setStartLights(n) {
if (!this.scene || this._lightsShown === n) return; this._lightsShown = n;
this.scene.lights.forEach((grp, k) => { for (const m of grp) { if (k < n) { m.emissive.set(1, 0.05, 0.02); m.emissiveIntensity = 3; } else { m.emissive.set(0.05, 0, 0); m.emissiveIntensity = 1; } m.update(); } });
}

// progress helpers
progressOf(idx, lapsDone) { return lapsDone * this.td.N + this.td.fwd(this.td.startIdx, idx); }
get playerProgress() { return this.progressOf(this.pIdx, this.lapsDone); }

crossed(prev, cur, line) { const td = this.td; const a = td.fwd(line, prev), b = td.fwd(line, cur); return a > td.N / 2 && b < td.N / 2 && (td.N - a + b) < 60; }

updateTiming(dt) {
const td = this.td, prev = this.prevIdx, cur = this.pIdx; if (prev == null) return;
const lapT = this.time - this.lapStart;
// fill telemetry
if (this.lapsDone >= 0) {
let i = prev; let g = 0; const v = Math.abs(this.v) * 3.6;
while (i !== cur && g < 80) { i = td.idx(i + 1); this.curSpeed[i] = v; this.curTimeAt[i] = lapT; g++; }
this.ghostT = (this.ghostT || 0) + dt;
if (this.ghostT > 0.05) { this.ghostT = 0; const p = this.phys.getPosition(), q = this.phys.getRotation(); this.ghostRec.push([lapT, p.x, p.y, p.z, q.x, q.y, q.z, q.w]); }
}
// track limits
if (this.wheelsOff >= 4 && !this.inPit) {
this.offTimer += dt;
if (this.offTimer > 0.35 && !this.offCounted) {
this.offCounted = true; this.trackLimits++;
if (this.settings.mode === 'race') { if (this.trackLimits % 3 === 0) { this.penalty += 5; this.hud.flash('TRACK LIMITS: +5s PENALTY', 3); } else this.hud.flash('TRACK LIMITS WARNING ' + (this.trackLimits % 3) + '/3', 2); }
else if (this.lapValid && this.lapsDone >= 0) { this.lapValid = false; this.hud.flash('TRACK LIMITS - LAP INVALIDATED', 2.5); }
}
} else { this.offTimer = 0; this.offCounted = false; }
// sectors
if (this.crossed(prev, cur, td.sector2) && this.lapsDone >= 0) this.closeSector(0);
if (this.crossed(prev, cur, td.sector3) && this.lapsDone >= 0) this.closeSector(1);
// checkpoints (for gaps)
this.cpRecord(this.cps, 'P', prev, cur, this.lapsDone);
if (this.crossed(prev, cur, td.drsDetect)) this.detect['P' + this.lapsDone] = this.time;
// DRS eligibility
if (this.crossed(prev, cur, td.drsDetect)) {
if (this.settings.mode !== 'race') this.drsAllowed = true;
else {
const ahead = this.carAhead(this);
let gap = 99; if (ahead) { const t = this.detect[(ahead.isPlayer ? 'P' : ahead.id) + this.lapsDone]; if (t != null) gap = this.time - t; }
this.drsAllowed = this.lapsDone >= 1 && gap < 1.0; if (this.drsAllowed) this.hud.flash('DRS ENABLED', 1.5);
}
}
if (this.settings.mode !== 'race' && !this._drsInit) { this.drsAllowed = true; this._drsInit = true; }
// start/finish
if (this.crossed(prev, cur, td.startIdx)) {
if (this.lapsDone >= 0) {
this.closeSector(2);
const t = this.time - this.lapStart; this.lastLap = t;
const valid = this.lapValid && this.curSectors.every(x => x != null);
this.lapTimes.push({ t, valid }); if (this.settings.mode === 'quali' && this.lapTimes.length >= 2 && !this._qEnd) setTimeout(() => endQuali(this), 2200);
if (valid && (this.bestLap == null || t < this.bestLap)) {
const first = this.bestLap == null; this.bestLap = t; this.bestSpeed = Float32Array.from(this.curSpeed); this.bestTimeAt = Float32Array.from(this.curTimeAt); this.ghostBest = this.ghostRec.slice();
this.bestSectors = this.curSectors.slice();
this.hud.flash((first ? 'LAP ' : 'PERSONAL BEST ') + fmtTime(t), 3);
if (this.settings.mode !== 'race') { const key = this.trackKey(); const rec = this.records[key]; if (!rec || !rec.best || t < rec.best) { this.records[key] = { best: t, ghost: this.ghostBest, speed: Array.from(this.bestSpeed).map(x => isNaN(x) ? 0 : Math.round(x)), timeAt: Array.from(this.bestTimeAt).map(x => isNaN(x) ? 0 : +x.toFixed(2)), sectors: this.bestSectors }; try { localStorage.setItem('f1racer.records', JSON.stringify(this.records)); } catch (e) { } } }
} else this.hud.flash('LAP ' + fmtTime(t) + (valid ? '' : ' (INVALID)'), 2.5);
this.lastSectors = this.curSectors.slice();
this.coach.lapReport.push(Object.assign({}, this.coach.grades));
}
this.lapsDone++; this.lapStart = this.time; this.lapValid = true; this.curSectors = [null, null, null]; this.sectorStart = this.time;
this.curSpeed.fill(NaN); this.curTimeAt.fill(NaN); this.ghostRec = []; this.coach.grades = {};
if (this.settings.mode === 'race' && this.lapsDone >= this.settings.laps && !this.finished) this.finishRace();
else if (this.settings.mode === 'race' && this.lapsDone === this.settings.laps - 1) this.hud.flash('FINAL LAP', 2);
}
}

closeSector(k) {
if (this.curSectors[k] != null) return;
const t = this.time - this.sectorStart; this.sectorStart = this.time; this.curSectors[k] = t;
let col = 'yellow';
if (this.sessionBestSectors[k] == null || t < this.sessionBestSectors[k]) { this.sessionBestSectors[k] = t; col = 'purple'; }
else if (this.bestSectors[k] == null || t < this.bestSectors[k]) col = 'green';
this.hud.sectorFlash(k, t, col);
}

cpRecord(store, id, prev, cur, lapsDone) {
const td = this.td; const per = Math.floor(td.N / 24); const a = td.fwd(td.startIdx, prev), b = td.fwd(td.startIdx, cur);
const ka = Math.floor(a / per), kb = Math.floor(b / per);
if (kb !== ka && (b - a + td.N) % td.N < 80) { store[id + ':' + (lapsDone * 100 + kb)] = this.time; store[id + ':last'] = lapsDone * 100 + kb; }
}
gapBetween(idA, idB) { // seconds that B is behind A at B's last checkpoint
const k = this.cps[idB + ':last']; if (k == null) return null; const tb = this.cps[idB + ':' + k], ta = this.cps[idA + ':' + k]; if (ta == null || tb == null) return null; return tb - ta;
}
standings() {
const list = this.cars.map(c => ({ car: c, prog: c.isPlayer ? this.playerProgress : c.progress, id: c.isPlayer ? 'P' : c.id, finishT: c.isPlayer ? this.finishTime : c.finishTime, retired: c.isPlayer ? !!this.dnf : !!c.retired }));
list.sort((a, b) => { if (a.retired !== b.retired) return a.retired ? 1 : -1; if (a.finishT != null && b.finishT != null) return a.finishT - b.finishT; if (a.finishT != null) return -1; if (b.finishT != null) return 1; return b.prog - a.prog; });
return list;
}
carAhead(car) { const st = this.standings(); const i = st.findIndex(s => s.car === car || (car.isPlayer && s.car.isPlayer)); return i > 0 ? st[i - 1].car : null; }

finishRace() {
try { tyreRulePenalty(this); } catch (e) { }
this.finished = true; this.finishTime = this.time - (this.raceStart || 0) + this.penalty; this.state = 'finished';
this.hud.flash('CHEQUERED FLAG!', 3);
setTimeout(() => this.hud.showResults(), 2500);
}

// ------------------------------------------------------------ pit stops
updatePit(dt) {
const td = this.td, p = this.pit;
const atBox = Math.abs(td.fwd(td.pitBox, this.pIdx) < td.N / 2 ? td.fwd(td.pitBox, this.pIdx) : td.fwd(td.pitBox, this.pIdx) - td.N) <= 3 && this.inPit;
if (p.state === 'none' && atBox && Math.abs(this.v) < 1.5) { p.state = 'stopped'; p.t = 0; p.next = this.pitPlan.compound; const nb = (this.broken.fw ? 1 : 0) + (this.broken.rw ? 1 : 0) + this.broken.w.filter(x => x).length; p.dur = 2.1 + Math.random() * 0.6 + (this.wingDamage > 0.05 || nb ? 3 + nb * 3 : 0); this.hud.flash('PIT STOP - ' + COMPOUNDS[p.next].name + 'S', p.dur); }
if (p.state === 'stopped') {
p.t += dt;
if (p.t >= p.dur) {
this.compound = p.next; this.setCompoundVisual(); this.tyres = [0, 1, 2, 3].map(() => ({ wear: 0, temp: 80 })); this.repairAll();
p.state = 'leaving'; this.lastStop = p.t; this.hud.flash('GO GO GO! ' + COMPOUNDS[this.compound].name + 'S fitted - ' + p.t.toFixed(1) + 's stop', 2.5); this.pitPlan.box = false; if (this.autoPit) this.autoPit = 'out';
}
}
if (p.state === 'leaving' && !this.inPit) p.state = 'none';
// auto drive into the pit lane when a stop is requested
const driving = this.state === 'go' || this.state === 'running' || this.state === 'finished';
if (this.pitPlan.box && !this.autoPit && driving) { const dE = td.fwd(this.pIdx, td.pitFrom) * td.ds; if (dE < 320 && dE > 30) { this.autoPit = 'in'; this.hud.flash('BOX BOX - pit lane autopilot', 2.5); Voice.say('Box, box. Box, box.', true); } }
if (this.autoPit === 'out' && !this.inPit && isNaN(td.pitLat[this.pIdx])) { this.autoPit = null; this.hud.flash('YOU HAVE CONTROL', 1.5); }
if (this.autoPit === 'in' && !this.pitPlan.box) this.autoPit = null;
// engineer suggests a stop
this.engineerT -= dt; if (this.engineerT <= 0) { this.engineerT = 5; const wear = this.tyres.reduce((a, t) => a + t.wear, 0) / 4; const wrongTyre = this.wetness ? !COMPOUNDS[this.compound].wet : COMPOUNDS[this.compound].wet; if (!this.pitPlan.box && !this.autoPit && (wear > 0.6 || this.broken.fw || this.wingDamage > 0.35 || wrongTyre)) { if (wrongTyre) this.pitPlan.compound = this.wetness ? 'I' : 'M'; this.hud.engineer(wrongTyre ? (this.wetness ? 'It\'s wet out there. Box for inters? (E)' : 'Track is dry. Box for slicks? (E)') : wear > 0.6 ? 'Tyres are gone. Box this lap? (E)' : 'Front wing damage. Box this lap? (E)'); this.engineerT = 45; } }
if (this.crew) this.crew.update(dt);
}

// ------------------------------------------------------------ corner coach (bonus feature)
updateCoach(dt) {
if (this.lapsDone < 0 && this.settings.mode === 'race' && this.state !== 'go') return;
const td = this.td, i = this.pIdx; const C = this.coach;
if (!C.cur) {
for (const c of td.corners) {
const d = td.fwd(i, c.start) * td.ds;
if (d < 320 && d > 250) { C.cur = { c, vmin: 1e9, brakeIdx: null, off: false }; break; }
}
} else {
const cc = C.cur; const c = cc.c;
if (this.brk > 0.3 && cc.brakeIdx == null && td.fwd(i, c.minIdx) < td.N / 2) cc.brakeIdx = i;
const inside = td.fwd(c.start, i) <= td.fwd(c.start, c.end) + 4;
if (inside || td.fwd(i, c.start) < 160) { cc.vmin = Math.min(cc.vmin, Math.abs(this.v)); if (this.wheelsOff >= 3) cc.off = true; }
if (td.fwd(c.end, i) > 8 && td.fwd(c.end, i) < td.N / 2) {
const target = c.vIdeal * CAL; const ratio = cc.vmin / target;
let grade = ratio >= 1.0 ? 'A+' : ratio >= 0.96 ? 'A' : ratio >= 0.91 ? 'B' : ratio >= 0.85 ? 'C' : ratio >= 0.75 ? 'D' : 'F';
let tip = '';
const early = cc.brakeIdx != null ? td.fwd(cc.brakeIdx, c.brakeIdx) * td.ds : 0;
if (cc.off) { grade = 'F'; tip = 'Ran wide - brake a little earlier and hit the apex'; }
else if (ratio < 0.91 && early > 25 && early < 400) tip = 'Brake later: you braked ~' + Math.round(early) + ' m early';
else if (ratio < 0.91) tip = 'Carry more speed: target ' + Math.round(target * 3.6) + ' km/h';
else if (ratio >= 1.0) tip = 'Mega! Faster than the target line';
else tip = 'Good corner';
C.grades[c.num] = { grade, v: cc.vmin * 3.6, target: target * 3.6 };
const best = C.best || (C.best = {}); if (!best[c.num] || cc.vmin * 3.6 > best[c.num].v) best[c.num] = { grade, v: cc.vmin * 3.6, target: target * 3.6 };
this.hud.coachPopup('T' + c.num + '  ' + Math.round(cc.vmin * 3.6) + ' km/h  ' + grade, tip, grade);
C.cur = null;
}
if (td.fwd(c.start, i) > td.N / 2 && td.fwd(i, c.start) > 400) C.cur = null; // reset / rewind safety
}
}

// ------------------------------------------------------------ ghost (bonus feature)
updateGhost(dt) {
const show = this.showGhost !== false && this.ghostBest && this.ghostBest.length > 10 && this.lapsDone >= 0 && (this.settings.mode !== 'race');
this.ghost.enabled = !!show; if (!show) return;
const t = this.time - this.lapStart; const g = this.ghostBest;
let lo = 0, hi = g.length - 1; if (t >= g[hi][0]) { this.ghost.enabled = false; return; }
while (hi - lo > 1) { const m = (lo + hi) >> 1; if (g[m][0] <= t) lo = m; else hi = m; }
const a = g[lo], b = g[hi]; const f = clamp((t - a[0]) / ((b[0] - a[0]) || 1), 0, 1);
this.ghost.setPosition(lerp(a[1], b[1], f), lerp(a[2], b[2], f), lerp(a[3], b[3], f));
const qa = this._qa || (this._qa = new pc.Quat()), qb = this._qb || (this._qb = new pc.Quat());
qa.set(a[4], a[5], a[6], a[7]); qb.set(b[4], b[5], b[6], b[7]); qa.slerp(qa, qb, f); this.ghost.setRotation(qa);
const sp = Math.hypot(b[1] - a[1], b[3] - a[3]) / ((b[0] - a[0]) || 1);
for (const w of this.ghost.wheels) w.spin.rotateLocal(sp * dt / 0.36 * 57.3, 0, 0);
}

// ------------------------------------------------------------ cameras
postUpdate(dt) {
if (this.state === 'menu' || this.state === 'intro' || !this.td) return;
const ph = this.phys, cam = this.cam, mode = this.camModes[this.camMode], back = this.key('v') || this.lookBackPad;
const wt = ph.getWorldTransform(); const v3 = this._cv || (this._cv = new pc.Vec3());
if (mode === 'cockpit' || mode === 'tcam') {
v3.set(0, mode === 'cockpit' ? 0.9 : 1.16, mode === 'cockpit' ? 0.32 : -0.06); wt.transformPoint(v3, v3); cam.setPosition(v3);
const q = this._cq || (this._cq = new pc.Quat()); const ql = this._cql || (this._cql = new pc.Quat());
ql.setFromEulerAngles(mode === 'cockpit' ? -2.5 : -5, back ? 0 : 180, 0); q.copy(ph.getRotation()).mul(ql); cam.setRotation(q);
cam.camera.fov = mode === 'cockpit' ? 74 : 66;
this.model.findByName('body').render.enabled = true;
} else if (mode === 'chase' || mode === 'far') {
const dist = mode === 'chase' ? 6.4 : 10.5, h = mode === 'chase' ? 1.85 : 3.3;
const cp = ph.getPosition(); const fr = this._cfr || (this._cfr = new pc.Vec3()); fr.copy(ph.forward).mulScalar(back ? 1 : -1); fr.y = 0; fr.normalize();
const f = this._cf || (this._cf = new pc.Vec3());
if (!this.camInit) { f.copy(fr); this.camInit = true; } else { f.lerp(f, fr, 1 - Math.exp(-dt * 7)); f.normalize(); }
this.camPos.set(cp.x - f.x * dist, cp.y + h, cp.z - f.z * dist);
this.camPos.y = Math.max(this.camPos.y, hAt(this.camPos.x, this.camPos.z) + 0.6);
cam.setPosition(this.camPos); cam.lookAt(cp.x + f.x * 3, cp.y + 0.8, cp.z + f.z * 3);
cam.camera.fov = 58 + Math.min(10, Math.abs(this.v || 0) * 0.08);
} else if (mode === 'heli') {
const cp = ph.getPosition(); const fw = ph.forward; const fx = -fw.x, fz = -fw.z; const fl = Math.hypot(fx, fz) || 1; const hx = fx / fl, hz = fz / fl;
this._hca = (this._hca || 0) + dt * 0.04; const side = 0.35 + Math.sin(this._hca) * 0.65;
// TV helicopter: an oblique long-lens shot from behind and to the side; if a hill is in the way, fly round it instead of climbing straight up
const pref = side * 0.9, needFor = (ang, D, H0) => { const ca = Math.cos(ang), sa = Math.sin(ang); const wx = cp.x - (hx * ca - hz * sa) * D, wz = cp.z - (hz * ca + hx * sa) * D; let need = cp.y + H0; for (let s2 = 0.15; s2 <= 1.001; s2 += 0.085) { const x = lerp(cp.x, wx, s2), z = lerp(cp.z, wz, s2); need = Math.max(need, cp.y + (hAt(x, z) + 18 - cp.y) / s2); } need = Math.max(need, hAt(wx, wz) + 60); return [wx, need, wz]; };
let bestW = null, bs = 1e9; for (const da of [0, 0.35, -0.35, 0.7, -0.7, 1.1, -1.1, 1.6, -1.6, 2.2, -2.2]) { const ang = pref + da; const city3d = this.td && this.td.g3dGroup && this.td.g3dGroup.enabled; const w = needFor(ang, city3d ? 240 : 250, city3d ? 230 : 105); /* above the real rooftops when the 3D city is on */ const sc_ = (w[1] - cp.y - (city3d ? 230 : 105)) * 1.6 + Math.abs(da) * 40 + (this._hAng != null ? Math.abs(Math.atan2(Math.sin(ang - this._hAng), Math.cos(ang - this._hAng))) * 25 : 0); if (sc_ < bs) { bs = sc_; bestW = [w, ang]; } }
this._hAng = bestW[1]; const want = new pc.Vec3(bestW[0][0], Math.min(bestW[0][1], cp.y + 420), bestW[0][2]);
if (!this._hcp || this._hcp.distance(want) > 400) this._hcp = want.clone(); else this._hcp.lerp(this._hcp, want, 1 - Math.exp(-dt * 1.2));
cam.setPosition(this._hcp); cam.lookAt(cp.x + hx * 12, cp.y, cp.z + hz * 12); cam.camera.fov = 17; this.heli.e.enabled = false;
} else {
const cp = ph.getPosition(); let best = null, bd = 1e9;
const ck = this.tvCamFor ? this.tvCamFor[this.pIdx] : -1; if (ck >= 0 && this.tvCams[ck]) { best = this.tvCams[ck]; bd = best.distance(cp); } else for (const c of this.tvCams) { const d = c.distance(cp); if (d < bd) { bd = d; best = c; } }
cam.setPosition(best); cam.lookAt(cp.x, cp.y + 0.6, cp.z);
cam.camera.fov = clamp(2 * Math.atan(7 / bd) * 57.3, 5, 55);
}
this.applyShake(dt);
}

applyShake(dt) {
const av = Math.abs(this.v || 0); const mode = this.camModes[this.camMode]; const inCar = mode === 'cockpit' || mode === 'tcam';
if (this._near0 === undefined) this._near0 = this.cam.camera.nearClip; this.cam.camera.nearClip = mode === 'heli' ? 3 : mode === 'tv' ? 1.5 : mode === 'far' ? 0.3 : mode === 'chase' ? 0.2 : mode === 'tcam' ? 0.1 : 0.06;
let a = (inCar ? 0.006 : 0.012) * Math.pow(av / 90, 2) + (this.camRumble ? (inCar ? 0.012 : 0.03) : 0);
if (this.shakeT > 0) { this.shakeT -= Math.max(dt, 1 / 120); a += Math.min(0.35, this.shakeT * 0.4); }
if (a > 0.0005 && dt > 0) this.cam.translateLocal((Math.random() - 0.5) * a, (Math.random() - 0.5) * a, 0);
}

idleCamera(dt) {
if (!this.td) return;
if (!this.creatorOpen && this.driverEnt) this.updateDriverPreview();
if (this.creatorOpen && this.driverEnt) {
this.creatorA = (this.creatorA || 0) + dt * 0.5; const e = this.driverEnt, p = e.getPosition(); e.setEulerAngles(0, this.driverFace + Math.sin(this.creatorA) * 40, 0);
const a = this.driverFace * Math.PI / 180, fx = Math.sin(a), fz = Math.cos(a), rx = Math.cos(a), rz = -Math.sin(a);
this.cam.setPosition(p.x + fx * 3.9 - rx * 0.9, p.y + 1.35, p.z + fz * 3.9 - rz * 0.9); this.cam.lookAt(p.x - rx * 0.55, p.y + 1.0, p.z - rz * 0.55); this.cam.camera.fov = 38; return;
}
this.idleA = (this.idleA || 0) + dt * 0.12;
const cp = this.phys.getPosition();
this.cam.setPosition(cp.x + Math.cos(this.idleA) * 9, cp.y + 2.4, cp.z + Math.sin(this.idleA) * 9);
this.cam.lookAt(cp.x, cp.y + 0.5, cp.z); this.cam.camera.fov = 50;
}

// ------------------------------------------------------------ flashback
recordSnapshot(dt) {
this.snapT += dt; if (this.snapT < 0.1) return; this.snapT = 0;
const rb = this.phys.rigidbody;
this.snapshots.push({ time: this.time, pos: this.phys.getPosition().clone(), rot: this.phys.getEulerAngles().clone(), lv: rb.linearVelocity.clone(), av: rb.angularVelocity.clone(), pIdx: this.pIdx, lapsDone: this.lapsDone, lapStart: this.lapStart, sectorStart: this.sectorStart, curSectors: this.curSectors.slice(), gear: this.gear, battery: this.battery, broken: JSON.parse(JSON.stringify(this.broken)), wingDamage: this.wingDamage, ai: this.ai.map(a => a.snap()) });
if (this.snapshots.length > 120) this.snapshots.shift();
}
flashback(fromCrash) { this._pv = null; this._hit = null;
if (this.snapshots.length < 5 || (this.state === 'finished' && !fromCrash)) return;
const target = this.time - 5; let s = this.snapshots[0];
for (const x of this.snapshots) if (x.time <= target) s = x;
this.snapshots = this.snapshots.filter(x => x.time <= s.time);
const rb = this.phys.rigidbody; rb.teleport(s.pos, s.rot); rb.linearVelocity = s.lv; rb.angularVelocity = s.av;
this.time = s.time; this.pIdx = s.pIdx; this.prevIdx = s.pIdx; this.lapsDone = s.lapsDone; this.lapStart = s.lapStart; this.sectorStart = s.sectorStart; this.curSectors = s.curSectors; this.gear = s.gear; this.battery = s.battery;
this.ai.forEach((a, k) => a.restore(s.ai[k]));
this.repairAll(); if (s.broken) { if (s.broken.fw) this.breakPart('fw', null, true); if (s.broken.rw) this.breakPart('rw', null, true); s.broken.w.forEach((x, i) => { if (x) this.breakPart('w' + i, null, true); }); } this.wingDamage = s.wingDamage || 0;
this.clearDebris(s.time); this._lastHit = -9; this.slowmo = 0; this.flipT = 0; this.stuckT = 0;
this.coach.cur = null;
if (this.settings.mode !== 'race') this.lapValid = false;
this.hud.flash('FLASHBACK  -5s', 1.5);
}
}

// =====================================================================
//  AI DRIVER
// =====================================================================
class AIDriver {
constructor(game, team, skill, gridSlot) {
this.game = game; this.team = team; this.skill = skill; this.id = 'A' + (team.uid || team.short); this.name = team.driver;
const td = game.td; this.td = td;
this.model = buildCarModel(game.app, team, { wheels: true });
this.model.addComponent('collision', { type: 'box', halfExtents: new pc.Vec3(0.72, 0.32, 2.45), linearOffset: new pc.Vec3(0, 0.45, 0.1) });
this.model.addComponent('rigidbody', { type: 'kinematic' }); this.model.aiRef = this;
this.sparkT = Math.random(); this.sparkOn = false;
game.app.root.addChild(this.model);
this.s = gridSlot.idx; this.v = 0; this.lapsDone = -1; this.extra = gridSlot.off - td.rlo[gridSlot.idx]; this.finishTime = null;
this.prof = td.profileFor(skill * CAL);
this.idx = gridSlot.idx; this.react = 0.15 + Math.random() * 0.35; this.drs = false;
this.mistakeT = 5 + Math.random() * 40;
this.place(0);
}
get progress() { return this.game.progressOf(this.idx, this.lapsDone); }
get lat() { return this.td.rlo[this.idx] + this.extra; }
snap() { return { s: this.s, v: this.v, lapsDone: this.lapsDone, extra: this.extra, idx: this.idx, retired: !!this.retired, brokenFW: !!this.brokenFW, spinT: this.spinT || 0 }; }
restore(o) { Object.assign(this, o); this.model.frontWing.enabled = !this.brokenFW; if (!this.retired) for (const w of this.model.wheels) w.enabled = true; this.place(0); }
crash(imp, vel) {
const g = this.game; if (this.retired || g.time - (this.lastCrash || -9) < 0.8) return; this.lastCrash = g.time;
const m = this.model;
if (!this.brokenFW) { spawnDebris(g, m.frontWing, vel, { mass: 9 }); m.frontWing.enabled = false; this.brokenFW = true; }
this.spinT = 1.2 + imp / 10000;
if (imp > 10000) spawnChunks(g, m.getPosition(), vel, this.team, 6);
if (imp > 14000) { const w = m.wheels[Math.floor(Math.random() * 4)]; spawnDebris(g, w.spin, vel, { mass: 12, cyl: { r: 0.36, w: 0.35 }, lift: 0.15 }); w.enabled = false; this.retired = true; lowerThird(g.hud, 'RETIREMENT', this.name + ' &middot; ' + this.team.name, '#ffd400', 4); if (g.startVSC) setTimeout(() => g.startVSC(this.name), 1500); }
}
destroy() { this.model.destroy(); }
update(dt) {
const g = this.game, td = this.td;
if (g.state === 'grid' || g.state === 'lights' || g.state === 'intro') { this.place(0); return; }
if (g.state === 'go' && g.time - (g.raceStart || 0) < this.react) { this.place(0); return; }
const i = this.idx, N = td.N; const C = CAR;
let target = this.prof[td.idx(i + 2)];
if (g.wetness) target *= target < CAR.vTop * 0.8 ? 0.9 : 0.98;
if (g.vsc) target *= 0.62; const scOn_ = !!(g.sc && g.sc.on); if (scOn_) target *= (this._gapAhead != null && this._gapAhead < 70) ? 0.7 : 0.9;
if (this.drs) target *= 1.04;
// occasional small mistakes (realism)
this.mistakeT -= dt; if (this.mistakeT < 0) { this.mistakeT = 20 + Math.random() * 60; this.slowT = 0.8 + Math.random() * 1.2; }
if (this.slowT > 0) { this.slowT -= dt; target *= 0.9; }
if (this.spinT > 0) { this.spinT -= dt; target = Math.min(target, 9); }
if (this.brokenFW) target *= 0.97;
if (this.retired) target = 0;
// traffic awareness
let avoid = null; const myProg = this.progress; this.draft = 1;
for (const o of g.cars) {
if (o === this) continue;
const op = o.isPlayer ? g.playerProgress : o.progress; let d = (op - myProg) * td.ds; if (d < -N * td.ds / 2) d += N * td.ds;
const ol = o.isPlayer ? g.lat : o.lat; const ov = o.isPlayer ? Math.abs(g.v) : o.v;
if (d > 0 && d < 90 && Math.abs(ol - this.lat) < 2.3) { if (!avoid || d < avoid.d) avoid = { d, ol, ov }; }
if (d > 3 && d < 35 && Math.abs(ol - this.lat) < 2.0) this.draft = Math.min(this.draft, 1 - 0.3 * (1 - d / 35));
}
if (scOn_) { let dsc = (g.sc.prog - myProg) * td.ds; if (dsc < -N * td.ds / 2) dsc += N * td.ds; if (dsc > 0 && dsc < 160 && (!avoid || dsc < avoid.d)) avoid = { d: dsc, ol: this.lat, ov: g.sc.v }; }
this._gapAhead = avoid ? avoid.d : null;
let wantExtra = this.extra * Math.exp(-dt * 0.3);
if (avoid) {
if (avoid.ov < this.v + 2 && !scOn_) {
const lim = td.hw - 1.3; const left = avoid.ol + 2.9, right = avoid.ol - 2.9; const base = td.rlo[i];
const canL = left < lim, canR = right > -lim;
const pick = canL && canR ? (Math.abs(left - this.lat) < Math.abs(right - this.lat) ? left : right) : canL ? left : canR ? right : null;
if (pick != null && avoid.d < 45) wantExtra = pick - base;
}
// never drive into the car ahead: brake so we stop closing before the gap runs out
const C0 = CAR, kdf0 = 0.5 * RHO * C0.ClA / C0.mass; const aBrk = 0.75 * C0.muBrake * (G + kdf0 * this.v * this.v);
const room = Math.max(0, avoid.d - (scOn_ ? 14 : 6.5) - this.v * 0.12);
const vSafe = Math.sqrt(avoid.ov * avoid.ov + 2 * aBrk * room);
target = Math.min(target, vSafe);
if (avoid.d < 7.5) { target = Math.min(target, avoid.ov - 1); this.v = Math.min(this.v, avoid.ov + Math.max(0, avoid.d - 5.8) * 2); }
}
const lim2 = td.hw - 1.2; wantExtra = clamp(td.rlo[i] + wantExtra, -lim2, lim2) - td.rlo[i];
if (this.retired) wantExtra = (this.lat >= 0 ? 1 : -1) * (td.hw + 5) - td.rlo[i];
this.extra += clamp(wantExtra - this.extra, -2.6 * dt, 2.6 * dt);
// longitudinal dynamics (same car model as the player)
const kdf = 0.5 * RHO * C.ClA / C.mass, kdr = 0.5 * RHO * C.CdA / C.mass * (this.draft || 1) * (this.drs && td.fwd(td.drsStart, this.idx) <= td.fwd(td.drsStart, td.drsEnd) ? 0.8 : 1); const v = this.v;
const aUp = Math.min(C.tracF * (G + kdf * v * v), C.power / (C.mass * Math.max(v, 5))) - kdr * v * v;
const aDn = C.muBrake * (G + kdf * v * v) + kdr * v * v;
this.v = Math.max(0, v + clamp(target - v, -aDn * dt, Math.max(0, aUp) * dt * (0.9 + this.skill * 0.1)));
// advance along the racing line
let adv = this.v * dt; let guard = 0;
while (adv > 0 && guard++ < 50) { const ii = Math.floor(this.s); const seg = td.rlds[td.idx(ii)]; const f = this.s - ii; const rem = (1 - f) * seg; if (adv < rem) { this.s += adv / seg; adv = 0; } else { adv -= rem; this.s = ii + 1; } }
if (this.s >= N) this.s -= N;
const prev = this.idx; this.idx = Math.floor(this.s) % N;
// timing
if (g.crossed(prev, this.idx, td.startIdx)) {
this.lapsDone++;
if (g.settings.mode === 'race' && this.lapsDone >= g.settings.laps && this.finishTime == null) this.finishTime = g.time - (g.raceStart || 0);
}
g.cpRecord(g.cps, this.id, prev, this.idx, this.lapsDone);
if (g.crossed(prev, this.idx, td.drsDetect)) {
g.detect[this.id + this.lapsDone] = g.time; const ahead = g.carAhead(this); let gap = 99;
if (ahead) { const t = g.detect[(ahead.isPlayer ? 'P' : ahead.id) + this.lapsDone]; if (t != null) gap = g.time - t; }
this.drs = this.lapsDone >= 1 && gap < 1.0;
}
if (td.fwd(td.drsStart, this.idx) > td.fwd(td.drsStart, td.drsEnd)) this.drs = false;
this.sparkT -= dt; if (this.sparkT <= 0) { this.sparkT = 0.15 + Math.random() * 0.4; this.sparkOn = !this.retired && this.v > 58 && Math.random() < 0.35; }
if (this.sparkOn && g.fx) { const p = this.model.getWorldTransform().transformPoint(new pc.Vec3((Math.random() - 0.5) * 0.8, 0.1, -2.0)); const f = this.model.forward; const vel = new pc.Vec3(-f.x * this.v, 0, -f.z * this.v); g.fx.sparksAt(p, vel, Math.random() < 0.5 ? 1 : 2); }
this.place(dt);
}
place(dt) {
const td = this.td; const i0 = Math.floor(this.s) % td.N, i1 = td.idx(i0 + 1), f = this.s - Math.floor(this.s);
const lat0 = td.rlo[i0] + this.extra, lat1 = td.rlo[i1] + this.extra;
const a = td.pointAt(i0, lat0), b = td.pointAt(i1, lat1);
const x = lerp(a[0], b[0], f), z = lerp(a[1], b[1], f);
const ah = td.pointAt(td.idx(i0 + 3), td.rlo[td.idx(i0 + 3)] + this.extra);
const yaw = Math.atan2(ah[0] - x, ah[1] - z) * 180 / Math.PI;
const TH = td.h || null; const hy = TH ? lerp(TH[i0], TH[i1], f) : 0, hy2 = TH ? TH[td.idx(i0 + 3)] : 0; const pitch = -Math.atan2(hy2 - hy, Math.hypot(ah[0] - x, ah[1] - z) || 1) * 180 / Math.PI;
this.model.setPosition(x, hy, z); this.model.setEulerAngles(pitch, yaw, 0);
if (dt > 0) {
const k = td.rlk[i0];
for (const w of this.model.wheels) { w.spin.rotateLocal(this.v * dt / 0.36 * 57.2958, 0, 0); if (w.front) w.setLocalEulerAngles(0, clamp(Math.atan(3.6 * k) * 57.3 * 1.2, -25, 25), 0); }
this.model.flap.setLocalEulerAngles(this.drs && td.fwd(td.drsStart, this.idx) <= td.fwd(td.drsStart, td.drsEnd) ? -50 : 0, 0, 0);
}
}
}


// =====================================================================
//  SKID MARKS
// =====================================================================
class SkidMarks {
constructor(app) {
this.app = app; this.max = 3000; this.pos = new Float32Array(this.max * 12); this.head = 0; this.last = [null, null, null, null]; this.dirty = false;
const ind = new Uint32Array(this.max * 6); for (let q = 0; q < this.max; q++) { const b = q * 4; ind.set([b, b + 1, b + 2, b, b + 2, b + 3], q * 6); }
this.mesh = new pc.Mesh(app.graphicsDevice); this.mesh.setPositions(this.pos); this.mesh.setIndices(ind); this.mesh.update(pc.PRIMITIVE_TRIANGLES);
const m = new pc.StandardMaterial(); m.useLighting = false; m.diffuse = new pc.Color(0, 0, 0); m.emissive = new pc.Color(0.03, 0.03, 0.03); m.opacity = 0.55; m.blendType = pc.BLEND_NORMAL; m.depthWrite = false; m.cull = pc.CULLFACE_NONE; m.update();
const mi = new pc.MeshInstance(this.mesh, m); mi.cull = false;
this.e = new pc.Entity('Skid Marks'); this.e.addComponent('render', { meshInstances: [mi], castShadows: false, receiveShadows: false }); app.root.addChild(this.e);
}
feed(i, p, sliding, surface) {
if (!sliding || surface === 'grass' || surface === 'gravel') { this.last[i] = null; return; }
const L = this.last[i];
if (!L) { this.last[i] = [p.x, p.z]; return; }
const dx = p.x - L[0], dz = p.z - L[1], d = Math.hypot(dx, dz); if (d < 0.5) return;
if (d < 6) {
const nx = -dz / d * 0.15, nz = dx / d * 0.15, y = hAt((L[0] + p.x) / 2, (L[1] + p.z) / 2) + 0.045, o = this.head * 12;
this.pos.set([L[0] + nx, y, L[1] + nz, L[0] - nx, y, L[1] - nz, p.x - nx, y, p.z - nz, p.x + nx, y, p.z + nz], o);
this.head = (this.head + 1) % this.max; this.dirty = true;
}
this.last[i] = [p.x, p.z];
}
flush() { if (!this.dirty) return; this.dirty = false; this.mesh.setPositions(this.pos); this.mesh.update(pc.PRIMITIVE_TRIANGLES); }
clear() { this.pos.fill(0); this.dirty = true; this.last = [null, null, null, null]; this.flush(); }
}

// =====================================================================
//  AUDIO (synthesised V6 hybrid engine, tyres, wind)
// =====================================================================
class F1Audio {
start() {
if (this.ctx) { if (this.ctx.state === 'suspended' && !this.paused) this.ctx.resume(); return; }
const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
const c = this.ctx = new AC(); const out = this.out = c.createGain(); out.gain.value = this.muted ? 0 : 0.5 * (this.vol == null ? 0.8 : this.vol); out.connect(c.destination);
const shaper = c.createWaveShaper(); const curve = new Float32Array(1024); for (let i = 0; i < 1024; i++) { const x = i / 512 - 1; curve[i] = Math.tanh(x * 2.2); } shaper.curve = curve;
this.lp = c.createBiquadFilter(); this.lp.type = 'lowpass'; this.lp.frequency.value = 1200; this.lp.Q.value = 0.7;
this.eg = c.createGain(); this.eg.gain.value = 0;
this.o1 = c.createOscillator(); this.o1.type = 'sawtooth';
this.o2 = c.createOscillator(); this.o2.type = 'sawtooth';
this.o3 = c.createOscillator(); this.o3.type = 'sine';
const g1 = c.createGain(); g1.gain.value = 0.32; const g2 = c.createGain(); g2.gain.value = 0.12; const g3 = c.createGain(); g3.gain.value = 0.45;
this.o1.connect(g1); this.o2.connect(g2); this.o3.connect(g3); g1.connect(shaper); g2.connect(shaper); g3.connect(shaper); shaper.connect(this.lp); this.lp.connect(this.eg); this.eg.connect(out);
// noise
const buf = c.createBuffer(1, c.sampleRate * 2, c.sampleRate); const d = buf.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
const mk = (type, f, q) => { const s = c.createBufferSource(); s.buffer = buf; s.loop = true; const fl = c.createBiquadFilter(); fl.type = type; fl.frequency.value = f; fl.Q.value = q; const g = c.createGain(); g.gain.value = 0; s.connect(fl); fl.connect(g); g.connect(out); s.start(); return g; };
this.squeal = mk('bandpass', 1100, 6); this.wind = mk('lowpass', 500, 0.7); this.rumble = mk('lowpass', 120, 1); this.crowd = mk('bandpass', 900, 0.6); this.crack = mk('highpass', 1800, 0.8);
this.turbo = c.createOscillator(); this.turbo.type = 'sine'; this.tg = c.createGain(); this.tg.gain.value = 0; this.turbo.connect(this.tg); this.tg.connect(out); this.turbo.start();
// AI engine (nearest car)
this.ao = c.createOscillator(); this.ao.type = 'triangle'; this.alp = c.createBiquadFilter(); this.alp.type = 'lowpass'; this.alp.frequency.value = 900; this.ag = c.createGain(); this.ag.gain.value = 0;
this.ao.connect(this.alp); this.alp.connect(this.ag); this.ag.connect(out);
for (const o of [this.o1, this.o2, this.o3, this.ao]) o.start();
}
setVolume(v, muted) { this.vol = v / 100; if (muted != null) this.muted = muted; if (this.out) this.out.gain.setTargetAtTime(this.muted ? 0 : 0.5 * this.vol, this.ctx.currentTime, 0.03); }
setPaused(p) { this.paused = p; if (!this.ctx) return; if (p) this.ctx.suspend(); else this.ctx.resume(); }
update(g, dt) {
if (!this.ctx || this.paused) return; const t = this.ctx.currentTime;
const f = g.rpm / 60 * 3; // V6 four-stroke firing frequency
this.o1.frequency.setTargetAtTime(f, t, 0.02); this.o2.frequency.setTargetAtTime(f * 2.01, t, 0.02); this.o3.frequency.setTargetAtTime(f * 0.5, t, 0.02);
this.lp.frequency.setTargetAtTime(500 + g.thr * 2200 + g.rpm * 0.09, t, 0.04);
this.eg.gain.setTargetAtTime(g.state === 'menu' || g.state === 'intro' ? 0 : 0.05 + g.thr * 0.16, t, 0.04);
const sp = Math.abs(g.v || 0);
this.squeal.gain.setTargetAtTime(clamp((g.slip || 0) * 1.6 - 0.25, 0, 0.35) * (sp > 4 ? 1 : 0), t, 0.05);
this.wind.gain.setTargetAtTime(Math.min(0.25, sp / 95 * 0.25), t, 0.1);
this.turbo.frequency.setTargetAtTime(2400 + g.rpm * 0.32, t, 0.05); this.tg.gain.setTargetAtTime(g.state === 'menu' || g.state === 'intro' ? 0 : 0.004 + g.thr * 0.012, t, 0.08);
this.crowd.gain.setTargetAtTime(g.state === 'menu' ? 0 : (g.state === 'grid' || g.state === 'lights' ? 0.07 : 0.025), t, 0.5);
if (g.gear !== this._gear) { if (this._gear != null && g.state !== 'menu') { this.crack.gain.cancelScheduledValues(t); this.crack.gain.setValueAtTime(g.gear > this._gear ? 0.16 : 0.24, t); this.crack.gain.setTargetAtTime(0, t + 0.02, 0.04); this.eg.gain.setValueAtTime(0.02, t); } this._gear = g.gear; }
const offR = (g.surf || []).filter(s => s === 'grass' || s === 'gravel' || s === 'curb').length;
this.rumble.gain.setTargetAtTime(offR && sp > 3 ? 0.35 : 0, t, 0.05);
let near = null, nd = 1e9; const p = g.phys.getPosition(); for (const a of g.ai) { const d = a.model.getPosition().distance(p); if (d < nd) { nd = d; near = a; } }
if (near && g.state !== 'menu' && near.v > 2) { const af = 12500 * near.v / 90 / 60 * 3; this.ao.frequency.setTargetAtTime(Math.max(200, af), t, 0.05); this.ag.gain.setTargetAtTime(0.1 / (1 + nd / 8), t, 0.05); } else this.ag.gain.setTargetAtTime(0, t, 0.1);
}
beep(n) { if (!this.ctx) return; const c = this.ctx, o = c.createOscillator(), g = c.createGain(); o.type = 'sine'; o.frequency.value = n >= 5 ? 880 : 660; g.gain.value = 0.08; g.gain.setTargetAtTime(0, c.currentTime + 0.08, 0.04); o.connect(g); g.connect(this.out); o.start(); o.stop(c.currentTime + 0.18); }
thud(k) { if (!this.ctx) return; const c = this.ctx, o = c.createOscillator(), g = c.createGain(); o.type = 'triangle'; o.frequency.value = 70; g.gain.value = 0.5 * k; g.gain.setTargetAtTime(0, c.currentTime + 0.05, 0.08); o.connect(g); g.connect(this.out); o.start(); o.stop(c.currentTime + 0.4); }
}


// =====================================================================
//  HUD + MENUS (HTML overlay)
// =====================================================================
const CSS = [
'#f1hud{position:fixed;inset:0;pointer-events:none;font-family:"Titillium Web",Arial,Helvetica,sans-serif;color:#fff;font-size:clamp(9px,1.55vmin,15px);user-select:none;z-index:10}',
'#f1hud .pan{background:rgba(12,12,16,.78);border-radius:.5em;padding:.45em .7em;box-shadow:0 2px 10px rgba(0,0,0,.35)}',
'#f1tl{position:absolute;left:.8em;top:.8em;min-width:13em}',
'#f1tl .row{display:flex;justify-content:space-between;gap:1em;line-height:1.45}',
'#f1tl .big{font-size:1.9em;font-weight:800;letter-spacing:.02em}',
'#f1tl .lbl{opacity:.6;font-size:.85em}',
'#f1sec{display:flex;gap:.25em;margin-top:.35em}#f1sec div{flex:1;height:.45em;border-radius:.2em;background:#444}',
'#f1delta{font-size:1.25em;font-weight:800}',
'#f1tower{position:absolute;right:.8em;top:.8em;min-width:11em;padding:.3em 0}',
'#f1tower .tr{display:flex;align-items:center;gap:.45em;padding:.05em .6em;font-size:.78em}',
'#f1tower .tr.me{background:rgba(217,119,87,.35)}#f1tower .pos{width:1.4em;text-align:right;font-weight:800}#f1tower .bar{width:.25em;height:1em;border-radius:.1em}#f1tower .nm{flex:1;font-weight:700}#f1tower .gp{opacity:.8;font-variant-numeric:tabular-nums}',
'#f1dash{position:absolute;left:50%;bottom:.8em;transform:translateX(-50%);width:27em;text-align:center}',
'#f1leds{display:flex;gap:.2em;justify-content:center;margin-bottom:.35em}#f1leds i{width:1.15em;height:.55em;border-radius:.3em;background:#333;display:block}',
'#f1dash .mid{display:flex;align-items:center;justify-content:space-between}',
'#f1gear{font-size:3.2em;font-weight:900;width:1.4em;line-height:1}#f1spd{font-size:2.1em;font-weight:800;font-variant-numeric:tabular-nums}#f1dash .u{font-size:.7em;opacity:.6}',
'#f1dash .chip{display:inline-block;padding:.1em .45em;border-radius:.3em;font-weight:800;font-size:.85em;background:#333;color:#999;margin:0 .1em}',
'#f1ers{height:.5em;background:#333;border-radius:.25em;overflow:hidden;margin:.25em 0 .1em}#f1ers b{display:block;height:100%;background:linear-gradient(90deg,#f5d000,#ffef6a)}',
'#f1tyres{display:grid;grid-template-columns:1fr 1fr;gap:.2em;width:4.2em}#f1tyres div{height:1.5em;border-radius:.35em;font-size:.7em;display:flex;align-items:center;justify-content:center;font-weight:800;color:#000}',
'#f1dmg{display:flex;flex-direction:column;align-items:center;gap:.2em}#f1dmg i{display:block;width:4.2em;height:.4em;border-radius:.2em;background:#2ee66b}',
'#f1map{position:absolute;left:.8em;bottom:.8em;padding:.3em}',
'#f1trace{position:absolute;right:.8em;bottom:.8em;padding:.3em}',
'#f1trace .t{font-size:.75em;opacity:.7;display:flex;justify-content:space-between;padding:0 .2em}',
'#f1msg{position:absolute;left:50%;top:22%;transform:translateX(-50%);font-size:1.9em;font-weight:900;text-shadow:0 2px 8px #000;text-align:center;white-space:nowrap;transition:opacity .3s}',
'#f1coach{position:absolute;left:50%;top:33%;transform:translateX(-50%);text-align:center;transition:opacity .4s;min-width:16em}',
'#f1coach .g{font-size:1.5em;font-weight:900}',
'#f1lights{position:absolute;left:50%;top:7%;transform:translateX(-50%);display:flex;gap:.6em;padding:.6em 1em}#f1lights i{width:2.6em;height:2.6em;border-radius:50%;background:#2a0000;display:block;border:.2em solid #111}#f1lights i.on{background:radial-gradient(#ff6a5a,#e00000);box-shadow:0 0 1.2em #f00}',
'#f1menu,#f1pause,#f1res,#f1crash{position:fixed;inset:0;background:radial-gradient(ellipse at top,rgba(30,30,40,.86),rgba(5,5,8,.95));pointer-events:auto;display:flex;align-items:center;justify-content:center;z-index:20;overflow:auto}',
'#f1hud .card{max-width:46em;width:94%;padding:1.4em 1.6em;font-size:1.05em}',
'#f1hud h1{margin:0;font-size:2.6em;font-weight:900;letter-spacing:.04em;font-style:italic}#f1hud h1 span{color:#d97757}',
'#f1hud h3{margin:1em 0 .4em;font-size:.85em;opacity:.65;letter-spacing:.12em}',
'#f1hud .opts{display:flex;flex-wrap:wrap;gap:.4em}',
'#f1hud button{font:inherit;font-weight:700;background:#24242c;color:#ddd;border:1px solid #3a3a46;border-radius:.4em;padding:.45em .9em;cursor:pointer}',
'#f1hud button.sel{background:#d97757;color:#111;border-color:#d97757}#f1hud button:hover{border-color:#d97757}',
'#f1hud button.go{background:#e10600;color:#fff;border:none;font-size:1.3em;padding:.55em 2.2em;margin-top:1em}',
'#f1hud input{font:inherit;width:6em;background:#111;color:#fff;border:1px solid #444;border-radius:.3em;padding:.35em}',
'#f1hud .help{font-size:.8em;opacity:.7;line-height:1.6;margin-top:1em;columns:2}',
'#f1hud table{width:100%;border-collapse:collapse;font-size:.95em}#f1hud td,#f1hud th{padding:.25em .4em;text-align:left;border-bottom:1px solid #2a2a33}',
'#f1hud .sub{opacity:.7;margin-top:.3em}',
'#f1pitm{position:absolute;right:.8em;bottom:7.5em;width:15em;pointer-events:auto;border-left:.3em solid #d97757}#f1pitm .h{font-weight:900;letter-spacing:.08em;font-size:.85em;opacity:.75;margin-bottom:.3em}#f1pitm .tb{display:flex;gap:.3em;margin:.35em 0}#f1pitm .tb button{flex:1;padding:.3em}#f1pitm .st{font-weight:800}#f1pitm .eng{color:#ffd400;font-weight:700;margin-bottom:.3em}',
'#f1steer{position:absolute;left:50%;bottom:8.6em;transform:translateX(-50%);width:22em;height:.35em;background:rgba(255,255,255,.18);border-radius:.2em;display:none}#f1steer b{position:absolute;top:-.3em;width:.5em;height:.95em;margin-left:-.25em;background:#d97757;border-radius:.2em;left:50%}',
'#f1pbtn{position:absolute;left:50%;top:.8em;transform:translateX(-50%);pointer-events:auto;cursor:pointer;font-weight:800;font-size:.9em;letter-spacing:.06em;padding:.4em .9em}#f1pbtn:hover{background:#d97757;color:#111}#f1sbtn{position:absolute;left:calc(50% + 4.6em);top:.8em;pointer-events:auto;cursor:pointer;font-size:.9em;padding:.4em .6em;z-index:30}#f1sbtn:hover{background:#d97757}',
'#f1hud .tabs{display:flex;gap:.4em;margin:1em 0 .2em;flex-wrap:wrap}#f1hud .tabs button{flex:1}',
'#f1hud .set{display:flex;align-items:center;justify-content:space-between;gap:1em;padding:.35em 0;border-bottom:1px solid #2a2a33}#f1hud .set .opts{justify-content:flex-end}',
'#f1hud input[type=range]{width:10em;accent-color:#d97757}',
'#f1hud kbd{display:inline-block;background:#2a2a33;border:1px solid #444;border-bottom-width:2px;border-radius:.3em;padding:0 .4em;font:inherit;font-size:.85em;font-weight:700;margin-right:.15em}'
].join('\n');

class HUD {
constructor(game) {
this.g = game; this.flashT = 0; this.coachT = 0; this.tick = 0;
this.style = document.createElement('style'); this.style.textContent = CSS; document.head.appendChild(this.style);
const d = this.root = document.createElement('div'); d.id = 'f1hud'; document.body.appendChild(d);
d.innerHTML = '<div id="f1tl" class="pan"></div><div id="f1tower" class="pan"></div>' +
'<div id="f1dash" class="pan"><div id="f1leds"></div><div class="mid"><div id="f1dmg"><i class="fw"></i><div id="f1tyres"></div><i class="rw"></i></div><div><div id="f1spd">0</div><div class="u" id="f1unit">KM/H</div></div><div id="f1gear">N</div><div style="width:7.5em;text-align:left"><div><span id="f1drs" class="chip">DRS</span><span id="f1pitl" class="chip" style="display:none">PIT</span><span id="f1tow" class="chip" style="display:none;background:#3f6bff;color:#fff">TOW</span></div><div id="f1ers"><b></b></div><div class="u" id="f1ersm">ERS</div><div class="u" id="f1assist"></div></div></div></div>' +
'<div id="f1map" class="pan"><canvas width="360" height="260" style="width:12em;height:8.7em"></canvas></div>' +
'<div id="f1trace" class="pan"><div class="t"><span>SPEED TRACE vs BEST</span><span id="f1tdel"></span></div><canvas width="440" height="150" style="width:15em;height:5.1em"></canvas></div>' +
'<div id="f1pbtn" class="pan" title="Pause (P / Esc)">&#10074;&#10074; PAUSE</div><div id="f1sbtn" class="pan" title="Sound on/off (N)"></div><div id="f1pitm" class="pan" style="display:none"></div><div id="f1steer"><b></b></div><div id="f1msg"></div><div id="f1coach" class="pan" style="opacity:0"></div><div id="f1lights" class="pan" style="display:none"><i></i><i></i><i></i><i></i><i></i></div>';
this.$ = (id) => d.querySelector('#' + id);
let leds = ''; for (let i = 0; i < 15; i++) leds += '<i></i>'; this.$('f1leds').innerHTML = leds; this.leds = Array.from(this.$('f1leds').children);
this.$('f1tyres').innerHTML = '<div></div><div></div><div></div><div></div>'; this.tyreEls = Array.from(this.$('f1tyres').children);
this.map = this.$('f1map').querySelector('canvas').getContext('2d'); this.trace = this.$('f1trace').querySelector('canvas').getContext('2d');
this.$('f1pbtn').onclick = () => { if (this.g.state !== 'menu' && !this.g.paused) this.g.togglePause(); };
this.$('f1sbtn').onclick = () => { this.g.audio.start(); this.g.setSound(null, !this.g.settings.muted); };
this.updateSoundBtn = () => { const s = this.g.settings; this.$('f1sbtn').innerHTML = s.muted || s.volume === 0 ? '&#128263;' : '&#128266;'; const sl = document.getElementById('f1hvol'); if (sl) sl.value = s.volume == null ? 80 : s.volume; const mb = document.getElementById('f1hmute'); if (mb) mb.textContent = s.muted ? 'Sound: OFF' : 'Sound: ON'; };
this.pauseTab = 'main';
this.setGameHud(false);
}
destroy() { this.root.remove(); this.style.remove(); }
setGameHud(on) { for (const id of ['f1tl', 'f1tower', 'f1dash', 'f1map', 'f1trace', 'f1pbtn']) this.$(id).style.display = on ? '' : 'none'; }

setTrack(td) {
const b = { minx: 1e9, maxx: -1e9, minz: 1e9, maxz: -1e9 }; for (const c of td.c) { b.minx = Math.min(b.minx, c[0]); b.maxx = Math.max(b.maxx, c[0]); b.minz = Math.min(b.minz, c[1]); b.maxz = Math.max(b.maxz, c[1]); }
const W = 360, H = 260, pad = 18; const s = Math.min((W - 2 * pad) / (b.maxx - b.minx), (H - 2 * pad) / (b.maxz - b.minz));
const ox = (W - (b.maxx - b.minx) * s) / 2, oz = (H - (b.maxz - b.minz) * s) / 2;
this.mapX = (x) => ox + (x - b.minx) * s; this.mapZ = (z) => oz + (z - b.minz) * s;
}

// ---------------- menus
showMenu() {
const g = this.g; g.autoPit = null; g.state = 'menu'; g.paused = false; g.crashMenu = false; g.slowmo = 0; g.app.timeScale = 1; this.setGameHud(false); this.hidePause(); this.hideResults(); this.hideCrash(); if (g.debris) g.clearDebris();
if (!this.menu) { this.menu = document.createElement('div'); this.menu.id = 'f1menu'; this.root.appendChild(this.menu); }
this.menu.style.display = 'flex'; if (this.vscEl) this.vscEl.style.display = 'none'; { const bc = document.getElementById('f1bc'); if (bc) bc.innerHTML = ''; const lt = document.getElementById('f1lt'); if (lt) lt.remove(); } if (this._goRace) { this._goRace = false; this.page = 'race'; this.renderMenu(); } else renderHome(this);
}
renderMenu() {
const s = this.g.settings, td = this.g.td; const rec = this.g.records[this.g.trackKey()];
const btn = (k, v, label) => '<button data-k="' + k + '" data-v="' + v + '" class="' + (String(s[k]) === String(v) ? 'sel' : '') + '">' + label + '</button>';
const tog = (k, label) => '<button data-t="' + k + '" class="' + (s[k] ? 'sel' : '') + '">' + label + ': ' + (s[k] ? 'ON' : 'OFF') + '</button>';
let h = '<div class="card pan"><h1>F1 <span>RACER</span></h1><div class="sub">' + td.name + (td.def && td.def.country ? ' (' + td.def.country + ')' : '') + ' &middot; ' + (td.length / 1000).toFixed(2) + ' km &middot; ' + td.corners.length + ' corners' + (rec && rec.best ? ' &middot; your record ' + fmtTime(rec.best) : '') + '</div>';
h += '<div class="opts" style="margin:.5em 0 .2em"><button id="f1homeb">&#9664; HOME</button><span class="sub" style="align-self:center;margin-left:.5em">Driver: <b>' + playerFull() + ' #' + PROFILE.num + '</b></span></div>' + soundRow(this.g);
if (s.mode === 'quali') s.mode = 'race';
h += '<h3>MODE</h3><div class="opts">' + btn('mode', 'race', 'Grand Prix vs AI') + btn('mode', 'tt', 'Time Trial + Ghost') + btn('mode', 'practice', 'Practice') + '</div>';
h += '<h3>CIRCUIT &middot; ' + (CIRCUITS.length - 1) + '-race calendar</h3><div class="opts"><select id="f1trk" style="font:inherit;padding:.45em .6em;border-radius:.4em;background:#1b1d24;color:#fff;border:1px solid #444;min-width:22em">' + CIRCUITS.map((d, n) => '<option value="' + d.id + '"' + (s.track === d.id ? ' selected' : '') + '>' + (d.id === 'lakeside' ? 'Lakeside (practice track)' : 'R' + n + ' &middot; ' + d.name + ' &middot; ' + d.country) + '</option>').join('') + (this.g.customDef ? '<option value="custom"' + (s.track === 'custom' ? ' selected' : '') + '>&#9999;&#65039; ' + this.g.customDef.name + ' (your track)</option>' : '') + (s.track === 'random' ? '<option value="random" selected>Random track</option>' : '') + '</select></div><div class="opts" style="margin-top:.4em">' + btn('track', 'random', 'Random circuit generator') + ' <span style="align-self:center">seed</span> <input id="f1seed" type="number" value="' + s.seed + '"> <button id="f1new">New random track</button></div>';
{ const W = this.g.weather || { tod: 'day', cond: 'sun' }; const ic = { sun: '&#9728;&#65039; Sunny', cloud: '&#9729;&#65039; Cloudy', rain: '&#127783;&#65039; Rain' }[W.cond]; const tn = { day: 'Day', dusk: 'Sunset', night: 'Night' }[W.tod];
h += '<h3>WEATHER &amp; TIME</h3><div class="opts">' + btn('weather', 'auto', 'Real weather') + btn('weather', 'sun', 'Sunny') + btn('weather', 'cloud', 'Cloudy') + btn('weather', 'rain', 'Rain') + '</div><div class="opts" style="margin-top:.4em">' + btn('tod', 'auto', 'Real time') + btn('tod', 'day', 'Day') + btn('tod', 'dusk', 'Sunset') + btn('tod', 'night', 'Night') + '</div><div class="sub">Forecast: <b>' + ic + ' &middot; ' + tn + '</b>' + (W.cond === 'rain' ? ' &middot; wet track, start on inters' : '') + '</div>'; }
h += '<div class="opts" style="margin-top:.5em">' + tog('real3d', 'Real 3D city (Google)') + (s.mode === 'race' ? tog('quali', 'Qualifying first') + tog('champ', 'Championship season') + tog('intro', 'TV intro') : '') + '</div>';
if (s.mode === 'race' && s.champ) { if (!CHAMP) newChamp(); const cal = CALENDAR(); if (CHAMP.round >= cal.length) { h += '<h3>SEASON COMPLETE</h3>' + champTable(CHAMP, 10) + '<div class="opts"><button id="f1champreset">Start a new season</button></div>'; } else { const id = cal[CHAMP.round]; if (s.track !== id) { s.track = id; setTimeout(() => this.applyTrack(), 0); } h += '<h3>CHAMPIONSHIP &middot; ROUND ' + (CHAMP.round + 1) + ' OF ' + cal.length + '</h3>' + champTable(CHAMP, 6) + '<div class="opts"><button id="f1champreset">Reset season</button></div>'; } }
if (s.mode === 'race') {
h += '<h3>RACE</h3><div class="opts">' + btn('laps', 3, '3 laps') + btn('laps', 5, '5 laps') + btn('laps', 10, '10 laps') + btn('laps', 20, '20 laps') + '</div>';
h += '<h3>AI DIFFICULTY</h3><div class="opts">' + btn('ai', 'Rookie', 'Rookie') + btn('ai', 'Pro', 'Pro') + btn('ai', 'Legend', 'Legend') + '</div>';
h += '<h3>GRID POSITION</h3><div class="opts">' + [1, 5, 10, 15, 20].map(p => btn('grid', p, 'P' + p)).join('') + '</div>';
}
h += '<h3>STARTING TYRES</h3><div class="opts">' + btn('compound', 'S', '<b style="color:#ff2a2a">S</b> Soft') + btn('compound', 'M', '<b style="color:#ffd400">M</b> Medium') + btn('compound', 'H', '<b>H</b> Hard') + '</div>';
h += '<h3>STEERING</h3><div class="opts">' + btn('steer', 'keys', 'Keyboard (A / D or arrows)') + btn('steer', 'mouse', 'Mouse (like a joystick)') + '</div>';
h += '<h3>ASSISTS</h3><div class="opts">' + tog('tc', 'Traction control') + tog('abs', 'ABS') + tog('line', 'Racing line') + tog('autoGear', 'Auto gears') + '</div>';
h += '<div style="text-align:center"><button class="go" id="f1go">START</button></div>';
h += '<div class="help"><b>W / &uarr;</b> throttle<br><b>S / &darr; / B</b> brake / reverse<br><b>A D / &larr; &rarr;</b> steer<br><b>SPACE</b> DRS (in zone)<br><b>Q</b> ERS mode<br><b>C</b> camera &middot; <b>V</b> look back<br><b>Mouse steering:</b> move the mouse left / right, arrows for gas &amp; brake<br><b>Z / X</b> gear down / up<br><b>M</b> auto/manual gears<br><b>R</b> reset car<br><b>BACKSPACE</b> flashback 5s<br><b>T</b> racing line &middot; <b>G</b> ghost<br><b>ESC</b> pause / corner report<br><b>Controller:</b> RT gas, LT or B brake, stick steer, A DRS, X ERS, Y camera, D-pad down flashback, LB/RB gears, START pause<br><b>E</b> pit stop (box this lap) &middot; <b>1/2/3</b> tyre choice</div></div>';
this.menu.innerHTML = h;
this.menu.querySelectorAll('button[data-k]').forEach(b => b.onclick = () => { let v = b.dataset.v; if (!isNaN(+v) && b.dataset.k !== 'compound') v = +v; s[b.dataset.k] = v; if (b.dataset.k === 'track') this.applyTrack(); else { if (b.dataset.k === 'weather' || b.dataset.k === 'tod') this.g.rollWeather(); this.renderMenu(); } });
this.menu.querySelectorAll('button[data-t]').forEach(b => b.onclick = () => { s[b.dataset.t] = !s[b.dataset.t]; this.renderMenu(); });
{ const cr = this.menu.querySelector('#f1champreset'); if (cr) cr.onclick = () => { newChamp(); this.renderMenu(); }; }
this.menu.querySelector('#f1homeb').onclick = () => renderHome(this); bindSoundRow(this.menu, this.g);
{ const sel = this.menu.querySelector('#f1trk'); if (sel) sel.onchange = () => { s.track = sel.value; this.applyTrack(); }; }
this.menu.querySelector('#f1seed').onchange = (e) => { s.seed = Math.max(1, Math.floor(+e.target.value || 1)); if (s.track === 'random') this.applyTrack(); };
this.menu.querySelector('#f1new').onclick = () => { s.seed = 1 + Math.floor(Math.random() * 99999); s.track = 'random'; this.applyTrack(); };
this.menu.querySelector('#f1go').onclick = () => { this.g.audio.start(); this.g.startSession(); };
}
applyTrack() {
const s = this.g.settings; this.menu.querySelector('.sub').textContent = 'Building circuit...';
setTimeout(() => {
const td = this.g.makeTrack();
this.g.loadTrack(td); const i = td.idx(td.startIdx - 30); this.g.placeCar(i, 0, 0); this.renderMenu();
}, 30);
}
hideMenu() { if (this.menu) this.menu.style.display = 'none'; this.setGameHud(true); }
onSessionStart() {
this.secMsg = null; this.secCols = ['#444', '#444', '#444'];
const race = this.g.settings.mode === 'race';
this.$('f1tower').style.display = race ? '' : 'none';
this.$('f1lights').style.display = race ? 'flex' : 'none';
this.$('f1trace').style.display = race ? 'none' : '';
}
showPause() {
if (!this.pause) { this.pause = document.createElement('div'); this.pause.id = 'f1pause'; this.root.appendChild(this.pause); }
this.pause.style.display = 'flex'; this.renderPause();
}
renderPause() {
const g = this.g, s = g.settings, tab = this.pauseTab || 'main'; const mph = s.units === 'mph'; const U = mph ? 'mph' : 'km/h', K = mph ? 2.23694 : 3.6;
const tb = (id, label) => '<button data-tab="' + id + '" class="' + (tab === id ? 'sel' : '') + '">' + label + '</button>';
let h = '<div class="card pan"><h1>PAUSED</h1>';
h += '<div class="tabs">' + tb('main', 'Game') + tb('settings', 'Settings') + tb('controls', 'Controls') + tb('coach', 'Corner Coach') + '</div>';
if (tab === 'main') {
const lapT = g.lapsDone >= 0 ? g.time - g.lapStart : null;
h += '<div class="sub" style="margin:.6em 0">' + g.td.name + ' &middot; ' + ({ race: 'Grand Prix', tt: 'Time Trial', practice: 'Practice' })[s.mode] + (s.mode === 'race' ? ' &middot; lap ' + Math.max(1, Math.min(s.laps, g.lapsDone + 1)) + '/' + s.laps : '') + ' &middot; best lap ' + fmtTime(g.bestLap) + '</div>';
h += '<div class="opts" style="flex-direction:column;align-items:stretch;gap:.5em;margin-top:.8em"><button id="f1res1" class="go" style="margin:0">RESUME</button><button id="f1prec">Recover car (repair + put back on track' + (s.mode === 'race' ? ', +10s' : '') + ')</button><button id="f1rst">Restart session</button><button id="f1mm">Quit to main menu</button></div>';
} else if (tab === 'settings') {
const tog = (k, label, desc) => '<div class="set"><div><b>' + label + '</b><div class="sub" style="font-size:.85em">' + desc + '</div></div><div class="opts"><button data-set="' + k + '" data-v="1" class="' + (s[k] ? 'sel' : '') + '">ON</button><button data-set="' + k + '" data-v="0" class="' + (!s[k] ? 'sel' : '') + '">OFF</button></div></div>';
h += tog('tc', 'Traction control', 'Stops wheelspin when you floor it');
h += tog('abs', 'ABS brakes', 'Stops the wheels locking up under hard braking');
h += tog('line', 'Racing line', 'Green = gas, yellow = lift, red = brake');
h += tog('autoGear', 'Automatic gears', 'Off = shift yourself with Z / X');
h += tog('ghostOn', 'Ghost car', 'Race your best lap (Time Trial & Practice)');
h += '<div class="set"><div><b>Camera</b></div><div class="opts">' + g.camModes.map((m, i) => '<button data-cam="' + i + '" class="' + (g.camMode === i ? 'sel' : '') + '">' + ({ cockpit: 'Cockpit', tcam: 'T-cam', chase: 'Chase', far: 'Far', tv: 'TV' })[m] + '</button>').join('') + '</div></div>';
h += '<div class="set"><div><b>Steering</b><div class="sub" style="font-size:.85em">Mouse = move the mouse left / right like a joystick</div></div><div class="opts"><button data-steer="keys" class="' + (s.steer !== 'mouse' ? 'sel' : '') + '">Keyboard</button><button data-steer="mouse" class="' + (s.steer === 'mouse' ? 'sel' : '') + '">Mouse</button></div></div>';
if (s.steer === 'mouse') h += '<div class="set"><div><b>Mouse sensitivity</b></div><div class="opts"><input id="f1msens" type="range" min="50" max="200" value="' + Math.round((s.mouseSens || 1) * 100) + '"><span id="f1msv" style="width:2.5em;text-align:right">' + Math.round((s.mouseSens || 1) * 100) + '%</span></div></div>';
h += '<div class="set"><div><b>Graphics</b><div class="sub" style="font-size:.85em">Low = faster on slow computers</div></div><div class="opts"><button data-gfx="high" class="' + (s.gfx !== 'low' ? 'sel' : '') + '">High</button><button data-gfx="low" class="' + (s.gfx === 'low' ? 'sel' : '') + '">Low</button></div></div>';
h += '<div class="set"><div><b>Speed units</b></div><div class="opts"><button data-units="kmh" class="' + (!mph ? 'sel' : '') + '">km/h</button><button data-units="mph" class="' + (mph ? 'sel' : '') + '">mph</button></div></div>';
h += '<div class="set"><div><b>Sound volume</b></div><div class="opts"><input id="f1vol" type="range" min="0" max="100" value="' + (s.volume == null ? 80 : s.volume) + '"><span id="f1volv" style="width:2.5em;text-align:right">' + (s.volume == null ? 80 : s.volume) + '%</span></div></div>';
h += '<div class="set"><div><b>ERS mode</b></div><div class="opts">' + g.ersModes.map((m, i) => '<button data-ers="' + i + '" class="' + (g.ersMode === i ? 'sel' : '') + '">' + m + '</button>').join('') + '</div></div>';
} else if (tab === 'controls') {
const row = (k, c, a) => '<tr><td>' + a + '</td><td>' + k + '</td><td>' + c + '</td></tr>';
h += '<div style="max-height:52vh;overflow:auto;margin-top:.6em"><table><tr><th>Action</th><th>Keyboard</th><th>Controller</th></tr>' +
row('<kbd>W</kbd> or <kbd>&uarr;</kbd>', 'RT', 'Throttle') + row('<kbd>B</kbd>, <kbd>S</kbd> or <kbd>&darr;</kbd>', 'B or LT', 'Brake / reverse') + row('<kbd>A</kbd><kbd>D</kbd> or <kbd>&larr;</kbd><kbd>&rarr;</kbd> (or mouse)', 'Left stick', 'Steer') +
row('<kbd>Space</kbd>', 'A', 'DRS (green DRS zone only)') + row('<kbd>Q</kbd>', 'X', 'Change ERS mode') + row('<kbd>Z</kbd> / <kbd>X</kbd>', 'LB / RB', 'Gear down / up') + row('<kbd>M</kbd>', '-', 'Auto / manual gears') +
row('<kbd>C</kbd>', 'Y', 'Change camera') + row('<kbd>V</kbd> (hold)', 'Right stick click', 'Look back') + row('<kbd>Backspace</kbd>', 'D-pad down', 'Flashback (rewind 5s)') + row('<kbd>R</kbd>', 'View / Back', 'Reset car to track') +
row('<kbd>T</kbd>', '-', 'Racing line on / off') + row('<kbd>G</kbd>', '-', 'Ghost on / off') + row('<kbd>P</kbd> or <kbd>Esc</kbd>', 'Start / Menu', 'Pause') +
row('<kbd>E</kbd>', 'D-pad up', 'Pit stop: BOX THIS LAP (auto drives you in)') + row('<kbd>1</kbd>-<kbd>5</kbd>', 'D-pad', 'Pick Soft / Medium / Hard / Inter / Wet tyres for the stop') + '</table></div>' +
'<div class="sub" style="font-size:.85em;margin-top:.6em">Pit stop: drive into the pit lane (80 km/h limit), stop in the red box, pick tyres.</div>';
} else {
const C = g.coach.best || {}; let rows = '';
for (const c of g.td.corners) { const x = C[c.num]; rows += '<tr><td>T' + c.num + ' (' + (c.dir === 'L' ? 'left' : 'right') + ')</td><td>' + (x ? Math.round(x.v / 3.6 * K) + ' ' + U : '-') + '</td><td>' + Math.round(c.vIdeal * CAL * K) + ' ' + U + '</td><td><b>' + (x ? x.grade : '-') + '</b></td></tr>'; }
h += '<div class="sub" style="margin:.5em 0">Your best minimum speed in each corner vs. the target</div><div style="max-height:48vh;overflow:auto"><table><tr><th>Corner</th><th>You</th><th>Target</th><th>Grade</th></tr>' + rows + '</table></div>';
}
h += '<div class="sub" style="font-size:.8em;margin-top:1em;text-align:center">Press P or Esc to resume</div></div>';
this.pause.innerHTML = h;
const save = () => { try { localStorage.setItem('f1racer.settings', JSON.stringify(s)); } catch (e) { } };
const q = (sel) => this.pause.querySelector(sel), qa = (sel) => this.pause.querySelectorAll(sel);
qa('button[data-tab]').forEach(b => b.onclick = () => { this.pauseTab = b.dataset.tab; this.renderPause(); });
if (q('#f1res1')) q('#f1res1').onclick = () => g.togglePause();
if (q('#f1prec')) q('#f1prec').onclick = () => { g.togglePause(); g.crashMenu = true; g.crashChoice('recover'); };
if (q('#f1rst')) q('#f1rst').onclick = () => { g.paused = false; g.app.timeScale = 1; g.audio.setPaused(false); this.hidePause(); g.startSession(); };
if (q('#f1mm')) q('#f1mm').onclick = () => { g.audio.setPaused(false); this.showMenu(); };
qa('button[data-set]').forEach(b => b.onclick = () => { const k = b.dataset.set, v = b.dataset.v === '1'; s[k] = v; if (k === 'line') g.scene.root.racingLine.enabled = v; if (k === 'ghostOn') g.showGhost = v; save(); this.renderPause(); });
qa('button[data-cam]').forEach(b => b.onclick = () => { g.camMode = +b.dataset.cam; g.camInit = false; this.renderPause(); });
qa('button[data-steer]').forEach(b => b.onclick = () => { s.steer = b.dataset.steer; save(); this.renderPause(); });
const ms = q('#f1msens'); if (ms) ms.oninput = () => { s.mouseSens = +ms.value / 100; q('#f1msv').textContent = ms.value + '%'; save(); };
qa('button[data-gfx]').forEach(b => b.onclick = () => { s.gfx = b.dataset.gfx; save(); g.applyGraphics(); this.renderPause(); });
qa('button[data-units]').forEach(b => b.onclick = () => { s.units = b.dataset.units; save(); this.renderPause(); });
qa('button[data-ers]').forEach(b => b.onclick = () => { g.ersMode = +b.dataset.ers; this.renderPause(); });
const vol = q('#f1vol'); if (vol) vol.oninput = () => { q('#f1volv').textContent = vol.value + '%'; g.setSound(+vol.value, +vol.value === 0 ? s.muted : false); };
}
hidePause() { if (this.pause) this.pause.style.display = 'none'; this.pauseTab = 'main'; }
showResults() {
const g = this.g; if (!this.res) { this.res = document.createElement('div'); this.res.id = 'f1res'; this.root.appendChild(this.res); }
const st = g.standings(); let rows = ''; const lead = st[0];
st.forEach((x, k) => {
const c = x.car; const team = c.isPlayer ? (g.playerTeam || TEAMS[0]) : c.team; let gap = '';
if (x.retired) gap = 'DNF'; else if (k === 0) gap = x.finishT != null ? fmtTime(x.finishT) : 'running'; else if (x.finishT != null && lead.finishT != null) gap = '+' + (x.finishT - lead.finishT).toFixed(3); else { const lapsBehind = Math.floor((lead.prog - x.prog) / g.td.N); gap = lapsBehind > 0 ? '+' + lapsBehind + ' lap' + (lapsBehind > 1 ? 's' : '') : 'running'; }
rows += '<tr style="' + (c.isPlayer ? 'background:rgba(217,119,87,.3)' : '') + '"><td><b>' + (k + 1) + '</b></td><td><span style="display:inline-block;width:.3em;height:1em;background:' + team.c1 + ';margin-right:.4em;vertical-align:middle"></span>' + (c.isPlayer ? playerFull() : c.name) + '</td><td>' + team.name + '</td><td>' + gap + '</td></tr>';
});
let extra = ''; if (g.settings.mode === 'race' && g.settings.champ && !CHAMP) newChamp(); const champ = g.settings.mode === 'race' && g.settings.champ && CHAMP;
if (g.settings.mode === 'race') {
LAST_RACE = { id: g.settings.track, winner: st[0].car.isPlayer ? 'YOU' : st[0].car.name, p2: st[1] ? (st[1].car.isPlayer ? 'YOU' : st[1].car.name) : '', p3: st[2] ? (st[2].car.isPlayer ? 'YOU' : st[2].car.name) : '', you: g.dnf ? null : st.findIndex(x => x.car.isPlayer) + 1 };
const pod = st.slice(0, 3).map((x, k) => { const c = x.car; return { nm: c.isPlayer ? playerFull() : c.name, tm: c.isPlayer ? (g.playerTeam || TEAMS[0]) : c.team, k, me: c.isPlayer }; });
const box = (p, hh) => p ? '<div style="flex:1;text-align:center"><div style="font-weight:800' + (p.me ? ';color:#ffb37a' : '') + '">' + p.nm + '</div><div class="sub" style="margin:0 0 .3em">' + p.tm.name + '</div><div style="height:' + hh + 'em;background:linear-gradient(' + p.tm.c1 + ',' + p.tm.c2 + ');border-radius:.3em .3em 0 0;display:flex;align-items:center;justify-content:center;font-size:2em;font-weight:900;text-shadow:0 2px 4px #000">' + (p.k + 1) + '</div></div>' : '<div style="flex:1"></div>';
extra += '<div style="display:flex;align-items:flex-end;gap:.5em;margin:.8em 0 .2em">' + box(pod[1], 3.2) + box(pod[0], 4.4) + box(pod[2], 2.4) + '</div>';
if (champ) {
if (!g.champDone) { CHAMP.last = { id: g.settings.track, winner: st[0].car.isPlayer ? 'YOU' : st[0].car.name, p2: st[1] ? (st[1].car.isPlayer ? 'YOU' : st[1].car.name) : '', p3: st[2] ? (st[2].car.isPlayer ? 'YOU' : st[2].car.name) : '', you: g.dnf ? null : st.findIndex(x => x.car.isPlayer) + 1 }; g.champDone = true; st.forEach((x, k) => { const c = x.car; const key = c.isPlayer ? 'YOU' : c.name; const tm = c.isPlayer ? (g.playerTeam || TEAMS[0]) : c.team; CHAMP.pts[key] = (CHAMP.pts[key] || 0) + (!x.retired && k < 10 ? POINTS[k] : 0); CHAMP.teams[key] = { c1: tm.c1, name: tm.name }; }); CHAMP.round++; saveChamp(); }
extra += '<h3 style="margin:.8em 0 .3em">CHAMPIONSHIP after round ' + CHAMP.round + '</h3>' + champTable(CHAMP, 10);
}
}
const best = g.lapTimes.filter(l => l.valid).reduce((a, b) => (a == null || b.t < a ? b.t : a), null);
this.res.innerHTML = '<div class="card pan"><div class="sub" style="letter-spacing:.2em;color:#e10600;font-weight:800">' + gpOf(g)[2] + ' ' + gpOf(g)[0].toUpperCase() + '</div><h1>RACE <span>CLASSIFICATION</span></h1>' + (g.dnf ? '<div class="sub" style="color:#ff4a3a">You retired from the race (DNF)</div>' : '') + '<div class="sub">Your fastest lap: ' + fmtTime(best) + (g.penalty ? ' &middot; penalties: +' + g.penalty + 's' : '') + '</div>' + extra + '<table style="margin-top:1em"><tr><th>Pos</th><th>Driver</th><th>Team</th><th>Time</th></tr>' + rows + '</table><div class="opts" style="margin-top:1em">' + (champ ? (CHAMP.round < CALENDAR().length ? '<button id="f1next" class="go">NEXT ROUND &#9654;</button>' : '<button id="f1next" class="go">SEASON COMPLETE</button>') : '<button id="f1again">Race again</button>') + '<button id="f1mm2">Main menu</button><button id="f1cont">Keep driving</button></div></div>';
this.res.style.display = 'flex';
{ const a = this.res.querySelector('#f1again'); if (a) a.onclick = () => { this.hideResults(); g.startSession(); }; const nx = this.res.querySelector('#f1next'); if (nx) nx.onclick = () => { this.hideResults(); this._goRace = true; this.showMenu(); }; }
this.res.querySelector('#f1mm2').onclick = () => this.showMenu();
this.res.querySelector('#f1cont').onclick = () => this.hideResults();
}
showCrash(title, dmg, drivable) {
const g = this.g; if (!this.crash) { this.crash = document.createElement('div'); this.crash.id = 'f1crash'; this.root.appendChild(this.crash); }
const race = g.settings.mode === 'race';
this.crash.innerHTML = '<div class="card pan" style="text-align:center;max-width:30em"><h1 style="color:#ff4a3a">' + title + '</h1><div class="sub" style="margin:.4em 0 1em">Damage: ' + dmg + '</div>' +
'<div class="opts" style="flex-direction:column;align-items:stretch;gap:.5em">' +
'<button id="f1cfb" class="go" style="margin:0">&#8634; FLASHBACK (rewind 5s) &middot; Backspace</button>' +
'<button id="f1crec">Recover car: repair + back on track' + (race ? ' (+10s penalty)' : '') + ' &middot; R</button>' +
(drivable ? '<button id="f1ccont">Keep going with the damage &middot; Enter</button>' : '<div class="sub">The car can\'t drive like this (a wheel is gone or it\'s upside down)</div>') +
'<button id="f1crst">Restart session</button>' + (race ? '<button id="f1cret">Retire from the race (DNF)</button>' : '') + '</div></div>';
this.crash.style.display = 'flex';
const q = (s) => this.crash.querySelector(s);
q('#f1cfb').onclick = () => g.crashChoice('flashback'); q('#f1crec').onclick = () => g.crashChoice('recover');
if (q('#f1ccont')) q('#f1ccont').onclick = () => g.crashChoice('continue');
q('#f1crst').onclick = () => g.crashChoice('restart'); if (q('#f1cret')) q('#f1cret').onclick = () => g.crashChoice('retire');
}
hideCrash() { if (this.crash) this.crash.style.display = 'none'; }
hideResults() { if (this.res) this.res.style.display = 'none'; }

engineer(msg) { Voice.say(msg); this.engMsg = msg; this.pitMenuOpen = true; this.pitMenuT = 10; this.g.audio.beep(3); }
renderPitMenu(dt) {
const g = this.g, el = this.$('f1pitm'); this.pitMenuT = (this.pitMenuT || 0) - dt;
const show = g.state !== 'menu' && (this.pitMenuOpen && this.pitMenuT > 0 || g.pitPlan.box || g.autoPit || g.pit.state === 'stopped');
if (!show) { el.style.display = 'none'; this.pitMenuOpen = false; this.engMsg = null; return; }
el.style.display = 'block';
const wear = Math.round(g.tyres.reduce((a, t) => a + t.wear, 0) / 4 * 100); const pp = g.pitPlan;
const key = [pp.box, pp.compound, g.autoPit, g.pit.state, wear, this.engMsg, g.compound].join('|'); if (key === this._pitKey) return; this._pitKey = key;
const tb = (c) => '<button data-c="' + c + '" class="' + (pp.compound === c ? 'sel' : '') + '"><b style="color:' + COMPOUNDS[c].css + '">' + c + '</b></button>';
let status = pp.box ? 'BOX THIS LAP' : 'Stay out'; if (g.autoPit === 'in') status = 'ENTERING PITS...'; if (g.pit.state === 'stopped') status = 'STOPPED - crew working'; if (g.autoPit === 'out') status = 'PIT EXIT (80 km/h)';
el.innerHTML = (this.engMsg ? '<div class="eng">&#128251; ' + this.engMsg + '</div>' : '') + '<div class="h">PIT STRATEGY' + (g.wetness ? ' &middot; &#127783;&#65039; WET' : '') + '</div>' +
'<div>Now on: <b style="color:' + COMPOUNDS[g.compound].css + '">' + COMPOUNDS[g.compound].name + '</b> &middot; wear ' + wear + '%</div>' +
'<div class="tb">' + tb('S') + tb('M') + tb('H') + tb('I') + tb('W') + '</div>' +
'<div class="st" style="color:' + (pp.box ? '#2ee66b' : '#ccc') + '">' + status + '</div>' +
(g.autoPit || g.pit.state === 'stopped' ? '' : '<button id="f1boxbtn" style="width:100%;margin-top:.35em">' + (pp.box ? 'Cancel stop (E)' : 'BOX THIS LAP (E)') + '</button>') +
(g.broken.fw || g.wingDamage > 0.05 ? '<div class="sub">+ front wing repair</div>' : '');
el.querySelectorAll('button[data-c]').forEach(b => b.onclick = () => { pp.compound = b.dataset.c; g.pit.next = b.dataset.c; this.pitMenuT = 6; this._pitKey = null; });
const bb = el.querySelector('#f1boxbtn'); if (bb) bb.onclick = () => { g.togglePitRequest(); this._pitKey = null; };
}
// ---------------- messages
flash(msg, dur) { const m = this.$('f1msg'); m.textContent = msg; m.style.opacity = 1; this.flashT = dur || 1.6; }
coachPopup(title, tip, grade) {
if (this.g.settings.units === 'mph') { title = title.replace(/(\d+) km\/h/g, (m, n) => Math.round(n / 1.609) + ' mph'); tip = tip.replace(/(\d+) km\/h/g, (m, n) => Math.round(n / 1.609) + ' mph'); }
const col = { 'A+': '#b36bff', A: '#2ee66b', B: '#9be22e', C: '#ffd400', D: '#ff8a00', F: '#ff3030' }[grade] || '#fff';
const c = this.$('f1coach'); c.innerHTML = '<div class="g" style="color:' + col + '">' + title + '</div><div>' + tip + '</div>'; c.style.opacity = 1; this.coachT = 2.6;
}
sectorFlash(k, t, col) { this.secCols = this.secCols || ['#444', '#444', '#444']; this.secCols[k] = { purple: '#b36bff', green: '#2ee66b', yellow: '#ffd400' }[col]; if (k === 0) this.secCols = [this.secCols[0], '#444', '#444']; this.secMsg = 'S' + (k + 1) + ' ' + t.toFixed(3); }

// ---------------- per frame
update(dt) {
const g = this.g; this.tick += dt;
if (this.flashT > 0) { this.flashT -= dt; if (this.flashT <= 0) this.$('f1msg').style.opacity = 0; }
if (this.coachT > 0) { this.coachT -= dt; if (this.coachT <= 0) this.$('f1coach').style.opacity = 0; }
if (g.state === 'menu') { this.$('f1pitm').style.display = 'none'; return; }
this.renderPitMenu(dt);
// lights
const L = this.$('f1lights'); if (g.settings.mode === 'race') { const n = g.state === 'lights' ? g.lightsOn : 0; L.style.display = (g.state === 'grid' || g.state === 'lights') ? 'flex' : 'none'; Array.from(L.children).forEach((e, k) => e.className = k < n ? 'on' : ''); }
// dash (every frame)
const mph = g.settings.units === 'mph'; const sp = Math.round(Math.abs(g.v || 0) * (mph ? 2.23694 : 3.6)); this.$('f1spd').textContent = sp; this.$('f1unit').textContent = mph ? 'MPH' : 'KM/H';
this.$('f1gear').textContent = (g.v || 0) < -0.5 ? 'R' : g.gear;
const frac = clamp((g.rpm - 9000) / 3300, 0, 1); const lit = Math.round(frac * 15);
this.leds.forEach((e, k) => { e.style.background = k < lit ? (g.rpm > 12150 ? '#3f6bff' : k < 5 ? '#2ee66b' : k < 10 ? '#ff3030' : '#3f6bff') : '#333'; });
const drs = this.$('f1drs'); drs.style.background = g.drsOpen ? '#2ee66b' : (g.drsAllowed && g.drsZone ? '#1d6b33' : '#333'); drs.style.color = g.drsOpen ? '#000' : g.drsAllowed ? '#cfc' : '#888';
this.$('f1pitl').style.display = g.inPit ? 'inline-block' : 'none';
this.$('f1tow').style.display = (g.draft || 1) < 0.9 ? 'inline-block' : 'none';
const sm = g.settings.steer === 'mouse'; this.$('f1steer').style.display = sm ? 'block' : 'none'; if (sm) this.$('f1steer').firstChild.style.left = (50 - (g.mouseSteer || 0) * 50).toFixed(1) + '%';
this.$('f1ers').firstChild.style.width = (g.battery / 4e6 * 100).toFixed(1) + '%';
this.$('f1ersm').textContent = 'ERS ' + g.ersModes[g.ersMode] + ' ' + Math.round(g.battery / 4e6 * 100) + '%' + (g.Pers > 0 ? ' ⚡' : '');
if (this.tick < 0.1) return; this.tick = 0;
// ~10 Hz updates
this.$('f1assist').textContent = (g.settings.tc ? 'TC ' : '') + (g.settings.abs ? 'ABS ' : '') + (g.settings.autoGear ? 'AUTO' : 'MAN') + (g.wingDamage > 0.02 ? ' | WING ' + Math.round(g.wingDamage * 100) + '%' : '');
const comp = COMPOUNDS[g.compound];
g.tyres.forEach((t, k) => { const e = this.tyreEls[k]; if (g.broken && g.broken.w[k]) { e.style.background = '#222'; e.style.boxShadow = 'inset 0 0 0 .15em #ff3030'; e.style.color = '#ff3030'; e.textContent = 'X'; return; } const tc = t.temp < 80 ? '#5aa0ff' : t.temp > 118 ? '#ff4a3a' : '#2ee66b'; e.style.background = tc; e.style.color = '#000'; e.style.boxShadow = 'inset 0 -.25em 0 ' + comp.css; e.textContent = Math.round((1 - t.wear) * 100); });
const dcol = (x) => x >= 1 ? '#ff3030' : x > 0.5 ? '#ff8a00' : x > 0.15 ? '#ffd400' : '#2ee66b';
const fwEl = this.root.querySelector('#f1dmg .fw'), rwEl = this.root.querySelector('#f1dmg .rw');
fwEl.style.background = g.broken && g.broken.fw ? '#ff3030' : dcol(g.wingDamage); fwEl.style.opacity = g.broken && g.broken.fw ? 0.35 : 1;
rwEl.style.background = g.broken && g.broken.rw ? '#ff3030' : '#2ee66b'; rwEl.style.opacity = g.broken && g.broken.rw ? 0.35 : 1;
// timing panel
const lapT = g.lapsDone >= 0 ? g.time - g.lapStart : 0; const race = g.settings.mode === 'race';
let delta = null; if (g.bestTimeAt && g.lapsDone >= 0) { const bt = g.bestTimeAt[g.pIdx]; if (!isNaN(bt) && bt > 0) delta = lapT - bt; }
const st = race ? g.standings() : null; const myPos = st ? st.findIndex(x => x.car.isPlayer) + 1 : 0;
let h = '';
if (race) h += '<div class="row"><span class="big">P' + myPos + '<span class="lbl">/' + st.length + '</span></span><span class="big">LAP ' + Math.max(1, Math.min(g.settings.laps, g.lapsDone + 1)) + '<span class="lbl">/' + g.settings.laps + '</span></span></div>';
else h += '<div class="row"><span class="big">' + (g.settings.mode === 'tt' ? 'TIME TRIAL' : g.settings.mode === 'quali' ? 'QUALIFYING' : 'PRACTICE') + '</span><span class="big">L' + Math.max(0, g.lapsDone + 1) + '</span></div>';
h += '<div class="row"><span class="lbl">LAP</span><span style="color:' + (g.lapValid ? '#fff' : '#ff5050') + ';font-weight:800">' + (g.lapsDone >= 0 ? fmtTime(lapT) : 'OUT LAP') + '</span></div>';
h += '<div class="row"><span class="lbl">LAST</span><span>' + fmtTime(g.lastLap) + '</span></div>';
h += '<div class="row"><span class="lbl">BEST</span><span style="color:#b36bff">' + fmtTime(g.bestLap) + '</span></div>';
if (delta != null) h += '<div class="row"><span class="lbl">DELTA</span><span id="f1delta" style="color:' + (delta < 0 ? '#2ee66b' : '#ff5050') + '">' + fmtDelta(delta) + '</span></div>';
if (race && g.penalty) h += '<div class="row"><span class="lbl">PENALTY</span><span style="color:#ffd400">+' + g.penalty + 's</span></div>';
const sc = this.secCols || ['#444', '#444', '#444']; h += '<div id="f1sec"><div style="background:' + sc[0] + '"></div><div style="background:' + sc[1] + '"></div><div style="background:' + sc[2] + '"></div></div>';
if (this.secMsg) h += '<div class="lbl" style="margin-top:.2em">' + this.secMsg + '</div>';
this.$('f1tl').innerHTML = h;
// tower
if (race) {
let t = '<div class="th"><span>LAP ' + Math.max(1, Math.min(g.settings.laps, g.lapsDone + 1)) + ' / ' + g.settings.laps + '</span><span>' + gpOf(g)[1] + '</span></div>'; const lead = st[0];
st.forEach((x, k) => {
const c = x.car; const team = c.isPlayer ? (g.playerTeam || TEAMS[0]) : c.team; let gap;
if (k === 0) gap = 'LEADER'; else { const gg = g.gapBetween(lead.id, x.id); const lapsB = Math.floor((lead.prog - x.prog) / g.td.N); gap = lapsB >= 1 ? '+' + lapsB + 'L' : gg != null && gg > 0 ? '+' + gg.toFixed(1) : '+0.0'; }
if (x.finishT != null) gap = k === 0 ? 'FIN' : (lead.finishT != null ? '+' + (x.finishT - lead.finishT).toFixed(1) : 'FIN');
if (x.retired) gap = 'DNF';
const nm = c.isPlayer ? playerCode() : c.name.split(' ').pop().slice(0, 3).toUpperCase();
t += '<div class="tr' + (c.isPlayer ? ' me' : '') + '"><span class="pos">' + (k + 1) + '</span><span class="bar" style="background:' + team.c1 + '"></span><span class="nm">' + nm + '</span><span class="gp">' + gap + '</span>' + (function () { const cc = c.isPlayer ? g.compound : (g.wetness ? 'I' : ['S', 'M', 'H'][c.team.num % 3]); return '<span class="ty" style="border-color:' + COMPOUNDS[cc].css + ';color:' + COMPOUNDS[cc].css + '">' + cc + '</span>'; })() + (c.isPlayer && g.raceFL ? '<span class="fl">&#9201;</span>' : '') + '</div>';
});
this.$('f1tower').innerHTML = t;
}
this.drawMap(); if (!race) this.drawTrace(delta);
}
drawMap() {
const g = this.g, td = g.td, c = this.map; if (!this.mapX) return; c.clearRect(0, 0, 360, 260);
c.lineWidth = 7; c.strokeStyle = '#666'; c.lineJoin = 'round'; c.beginPath();
for (let i = 0; i <= td.N; i += 3) { const p = td.c[i % td.N]; i ? c.lineTo(this.mapX(p[0]), this.mapZ(p[1])) : c.moveTo(this.mapX(p[0]), this.mapZ(p[1])); } c.closePath(); c.stroke();
c.lineWidth = 3; c.strokeStyle = '#2ee66b'; c.beginPath(); for (let i = td.drsStart, k = 0; k <= td.fwd(td.drsStart, td.drsEnd); k += 3, i = td.idx(i + 3)) { const p = td.c[i]; k ? c.lineTo(this.mapX(p[0]), this.mapZ(p[1])) : c.moveTo(this.mapX(p[0]), this.mapZ(p[1])); } c.stroke();
const s = td.c[td.startIdx]; c.fillStyle = '#fff'; c.fillRect(this.mapX(s[0]) - 4, this.mapZ(s[1]) - 4, 8, 8);
for (const a of g.ai) { const p = a.model.getPosition(); c.fillStyle = a.team.c1; c.beginPath(); c.arc(this.mapX(p.x), this.mapZ(p.z), 5, 0, 7); c.fill(); }
if (g.ghost.enabled) { const p = g.ghost.getPosition(); c.fillStyle = 'rgba(255,255,255,.5)'; c.beginPath(); c.arc(this.mapX(p.x), this.mapZ(p.z), 5, 0, 7); c.fill(); }
const p = g.phys.getPosition(); c.fillStyle = '#d97757'; c.strokeStyle = '#fff'; c.lineWidth = 2; c.beginPath(); c.arc(this.mapX(p.x), this.mapZ(p.z), 7, 0, 7); c.fill(); c.stroke();
}
drawTrace(delta) {
const g = this.g, td = g.td, c = this.trace, W = 440, H = 150; c.clearRect(0, 0, W, H);
const X = (i) => td.fwd(td.startIdx, i) / td.N * W, Y = (v) => H - 6 - v / 360 * (H - 12);
c.strokeStyle = 'rgba(255,255,255,.08)'; c.lineWidth = 1; for (const v of [100, 200, 300]) { c.beginPath(); c.moveTo(0, Y(v)); c.lineTo(W, Y(v)); c.stroke(); }
const line = (arr, col, w) => { if (!arr) return; c.strokeStyle = col; c.lineWidth = w; c.beginPath(); let pen = false; for (let k = 0; k < td.N; k += 2) { const i = td.idx(td.startIdx + k); const v = arr[i]; if (isNaN(v) || v <= 0) { pen = false; continue; } const x = k / td.N * W; pen ? c.lineTo(x, Y(v)) : c.moveTo(x, Y(v)); pen = true; } c.stroke(); };
line(g.bestSpeed, '#b36bff', 2); line(g.curSpeed, '#2ee66b', 2.5);
const x = X(g.pIdx); c.strokeStyle = '#fff'; c.beginPath(); c.moveTo(x, 0); c.lineTo(x, H); c.stroke();
const el = this.$('f1tdel'); el.textContent = delta != null ? fmtDelta(delta) : (g.bestLap ? '' : 'set a lap'); el.style.color = delta != null && delta < 0 ? '#2ee66b' : '#ff5050';
}
}


// =====================================================================
//  EFFECTS: tyre smoke, dust, grass, sparks, impact bursts (CPU sprite particles)
// =====================================================================
let _fxTex = null;
function fxTex(app) {
if (_fxTex) return _fxTex;
_fxTex = canvasTex(app, 64, 64, (g, w, h) => { const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32); gr.addColorStop(0, 'rgba(255,255,255,1)'); gr.addColorStop(0.5, 'rgba(255,255,255,0.75)'); gr.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = gr; g.fillRect(0, 0, w, h); }, false);
return _fxTex;
}
class SpritePool {
constructor(app, n, o) {
this.o = o; this.items = []; this.head = 0;
const m = new pc.StandardMaterial(); m.useLighting = false; m.diffuse = new pc.Color(0, 0, 0); m.emissive = new pc.Color(o.color[0], o.color[1], o.color[2]);
m.opacityMap = fxTex(app); m.opacityMapChannel = 'a'; m.opacity = 1; m.blendType = o.add ? pc.BLEND_ADDITIVEALPHA : pc.BLEND_NORMAL; m.depthWrite = false; m.cull = pc.CULLFACE_NONE; m.update();
for (let k = 0; k < n; k++) {
const e = new pc.Entity('fxp'); e.addComponent('render', { type: 'plane', material: m, castShadows: false, receiveShadows: false });
e.enabled = false; app.root.addChild(e);
this.items.push({ e, mi: e.render.meshInstances[0], life: 0, max: 1, p: new pc.Vec3(), v: new pc.Vec3(), s0: 0.3, s1: 1, a: 1 });
}
}
emit(pos, vel, o) {
const it = this.items[this.head]; this.head = (this.head + 1) % this.items.length;
const R = () => Math.random() - 0.5, sp = this.o.spread || 0;
it.p.copy(pos); it.v.set(vel.x + R() * sp, vel.y + R() * sp * 0.5 + (this.o.rise || 0), vel.z + R() * sp);
it.max = it.life = (o && o.life) || this.o.life * (0.75 + Math.random() * 0.5);
it.s0 = this.o.s0 * (0.8 + Math.random() * 0.4); it.s1 = this.o.s1 * (0.8 + Math.random() * 0.4); it.a = (o && o.a) || this.o.alpha;
it.e.enabled = true;
}
update(dt, camPos) {
const o = this.o;
for (const it of this.items) {
if (it.life <= 0) continue;
it.life -= dt; if (it.life <= 0) { it.e.enabled = false; continue; }
it.v.y -= (o.gravity || 0) * dt; const d = Math.exp(-(o.drag || 0) * dt); it.v.mulScalar(d);
it.p.x += it.v.x * dt; it.p.y += it.v.y * dt; it.p.z += it.v.z * dt; { const fl = hAt(it.p.x, it.p.z) + 0.03; if (it.p.y < fl) { it.p.y = fl; it.v.y = Math.abs(it.v.y) * 0.3; } }
const t = 1 - it.life / it.max; const s = it.s0 + (it.s1 - it.s0) * t;
it.e.setPosition(it.p);
if (o.streak) { const sp = it.v.length(); const tg = this._tg || (this._tg = new pc.Vec3()); tg.copy(it.p).add(it.v); if (sp > 0.5) it.e.lookAt(tg); it.e.setLocalScale(s * 0.35, 1, Math.min(0.9, 0.06 + sp * 0.03)); }
else { it.e.lookAt(camPos); it.e.rotateLocal(90, 0, 0); it.e.setLocalScale(s, 1, s); }
it.mi.setParameter('material_opacity', it.a * (t < 0.1 ? t / 0.1 : 1 - (t - 0.1) / 0.9));
}
}
clear() { for (const it of this.items) { it.life = 0; it.e.enabled = false; } }
}
class FX {
constructor(game) {
const app = this.app = game.app; this.g = game;
this.smoke = new SpritePool(app, 1, { color: [1, 1, 1], life: 2.0, s0: 0.9, s1: 4.8, alpha: 0.8, spread: 1.4, rise: 0.9, drag: 1.2 });
this.dust = new SpritePool(app, 90, { color: [0.78, 0.66, 0.48], life: 1.6, s0: 0.8, s1: 3.8, alpha: 0.9, spread: 1.8, rise: 1.0, drag: 1.5 });
this.grass = new SpritePool(app, 60, { color: [0.45, 0.6, 0.3], life: 0.9, s0: 0.4, s1: 1.8, alpha: 0.85, spread: 1.6, rise: 1.3, drag: 2 });
this.sparks = new SpritePool(app, 320, { color: [1, 0.78, 0.3], add: true, streak: true, life: 0.4, s0: 0.2, s1: 0.08, alpha: 1, spread: 2.5, rise: 0, gravity: 12, drag: 0.4 });
this.spray = new SpritePool(app, 280, { color: [0.8, 0.83, 0.88], life: 0.9, s0: 0.9, s1: 4.5, alpha: 0.26, spread: 1.6, rise: 0.5, drag: 1.7 });
this.acc = {}; this.sparkT = 0; this._wp = new pc.Vec3(); this._v = new pc.Vec3();
}
timer(key, rate, dt) { this.acc[key] = (this.acc[key] || 0) + dt; let n = 0; while (this.acc[key] > rate) { this.acc[key] -= rate; n++; } return Math.min(n, 10); }
burst(pos, k) {
const z = pc.Vec3.ZERO; const n = Math.round(12 + k * 30);
for (let i = 0; i < n; i++) this.sparks.emit(pos, this._v.set((Math.random() - 0.5) * 12, 2 + Math.random() * 5, (Math.random() - 0.5) * 12), { life: 0.4 + Math.random() * 0.4 });
if (k > 0.25) for (let i = 0; i < 6; i++) this.smoke.emit(pos, this._v.set((Math.random() - 0.5) * 3, 1.5, (Math.random() - 0.5) * 3), { life: 1.6 });
if (k > 0.5) for (let i = 0; i < 8; i++) this.dust.emit(pos, this._v.set((Math.random() - 0.5) * 4, 1, (Math.random() - 0.5) * 4), { life: 2.2 });
}
sparksAt(pos, carVel, n) { for (let i = 0; i < n; i++) this.sparks.emit(pos, this._v.set(carVel.x * (0.8 + Math.random() * 0.1), 1.2 + Math.random() * 2.5, carVel.z * (0.8 + Math.random() * 0.1)), { life: 0.3 + Math.random() * 0.4 }); }
allOff() { }
clear() { this.spray.clear(); this.smoke.clear(); this.dust.clear(); this.grass.clear(); this.sparks.clear(); }
update(dt) {
const g = this.g; const V = g.veh.vehicle; if (!V || !g.surf) return;
const camPos = g.cam.getPosition(); const av = Math.abs(g.v || 0); const lv = g.phys.rigidbody.linearVelocity;
for (let i = 0; i < 4; i++) {
const W = V.getWheelInfo(i); const slip = 1 - W.get_m_skidInfo(); const s = g.surf[i]; const lost = g.broken.w[i];
const wp = this._wp.copy(g.wheelVis[i].parent.getPosition()); wp.y = hAt(wp.x, wp.z) + 0.15;
const lock = g.brk > 0.9 && !g.settings.abs && av > 8 && WHEELS[i].front;
const onRoad = s === 'road' || s === 'curb' || s === 'pit'; const spin = i >= 2 && (g.wheelspin || 0) > 0.15;
const carry = this._v.set(lv.x * 0.25, 0, lv.z * 0.25);
if (av > 4 && s === 'gravel') { const n = this.timer('d' + i, 0.04, dt); for (let k = 0; k < n; k++) this.dust.emit(wp, carry); }
if (av > 6 && s === 'grass') { const n = this.timer('g' + i, 0.05, dt); for (let k = 0; k < n; k++) this.grass.emit(wp, carry); }
if (lost && av > 3) { const n = this.timer('w' + i, 0.012, dt); this.sparksAt(wp.set(wp.x, hAt(wp.x, wp.z) + 0.05, wp.z), lv, n); }
}
// plank sparks at high speed (random bursts) and over curbs
this.sparkT -= dt;
if (this.sparkT <= 0) { this.sparkT = 0.12 + Math.random() * 0.3; this.sparkOn = (av > 55 && Math.random() < clamp((av - 55) / 30, 0.15, 0.6)) || (av > 35 && g.surf.includes('curb') && Math.random() < 0.6); }
if (this.sparkOn) { const n = this.timer('pl', 0.005, dt); const p = g.phys.getWorldTransform().transformPoint(new pc.Vec3((Math.random() - 0.5) * 0.8, 0.1, -2.0)); this.sparksAt(p, lv, n); }
if (g.wetness) {
if (av > 12) { const n = this.timer('spP', 0.035, dt); for (let k = 0; k < n; k++) { const p = g.phys.getWorldTransform().transformPoint(this._wp.set((Math.random() - 0.5) * 1.6, 0.35, -2.4)); this.spray.emit(p, this._v.set(lv.x * 0.55, 0.6, lv.z * 0.55)); } }
for (const a of (g.ai || [])) { if (a.v < 15 || a.retired) continue; const n = this.timer('sp' + a.id, 0.05, dt); if (!n) continue; const m = a.model; if (m.getPosition().distance(camPos) > 160) continue; const f = m.forward; for (let k = 0; k < n; k++) { const p = m.getWorldTransform().transformPoint(this._wp.set((Math.random() - 0.5) * 1.6, 0.35, -2.4)); this.spray.emit(p, this._v.set(-f.x * a.v * 0.55, 0.6, -f.z * a.v * 0.55)); } }
}
this.spray.update(dt, camPos);
this.smoke.update(dt, camPos); this.dust.update(dt, camPos); this.grass.update(dt, camPos); this.sparks.update(dt, camPos);
}
}
