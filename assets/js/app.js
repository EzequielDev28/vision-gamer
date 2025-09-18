/* ===============================
   Vision Gamer — App (anti-crosstalk + sliders + persistencia)
   - Cejas medidas vs comisuras del ojo (no párpado)
   - Supresión de cejas durante parpadeo
   - Ojos +20% más sensibles / Cejas -20% menos sensibles (defaults)
   - Sliders con localStorage y validaciones
   - Sin espejo (flipHorizontal:false), cap de FPS y downscale
================================== */

// ---------- UI ----------
const btnStart = document.getElementById('btn-start');
const btnStop  = document.getElementById('btn-stop');
const statusDot = document.getElementById('status-dot');

const video = document.getElementById('video');
const canvas = document.getElementById('overlay');
const ctx = canvas.getContext('2d', { alpha: true, desynchronized: true });

const blinkCountEl = document.getElementById('blink-count');
const mouthCountEl = document.getElementById('mouth-count');
const browCountEl  = document.getElementById('brow-count');

const earValEl = document.getElementById('ear-val');
const marValEl = document.getElementById('mar-val');
const browValEl= document.getElementById('brow-val');

const earBar = document.getElementById('ear-bar');
const marBar = document.getElementById('mar-bar');
const browBar= document.getElementById('brow-bar');

const earBaseEl = document.getElementById('ear-base');
const marBaseEl = document.getElementById('mar-base');
const browBaseEl= document.getElementById('brow-base');

const earLowEl  = document.getElementById('ear-low');
const earHighEl = document.getElementById('ear-high');

document.getElementById('year').textContent = new Date().getFullYear();

// Sliders + labels
const slEarLow   = document.getElementById('sl-ear-low');
const slEarHigh  = document.getElementById('sl-ear-high');
const slEarFrames= document.getElementById('sl-ear-frames');
const slEMA      = document.getElementById('sl-ema');

const slBrowHigh   = document.getElementById('sl-brow-high');
const slBrowFrames = document.getElementById('sl-brow-frames');

const lblEarLow   = document.getElementById('lbl-ear-low');
const lblEarHigh  = document.getElementById('lbl-ear-high');
const lblEarFrames= document.getElementById('lbl-ear-frames');
const lblEMA      = document.getElementById('lbl-ema');

const lblBrowHigh   = document.getElementById('lbl-brow-high');
const lblBrowFrames = document.getElementById('lbl-brow-frames');

const btnSave  = document.getElementById('btn-save');
const btnReset = document.getElementById('btn-reset');

// ---------- Config por defecto (con tus % ya aplicados) ----------
// ---------- Config por defecto (tus nuevos defaults) ----------
const DEFAULT_CFG = {
  // OJOS
  EAR:  { 
    lowOffset: 0.120,   // cerrar (antes 0.040)
    highOffset: 0.090,  // abrir  (antes 0.024)
    minOnFrames: 2,
    minOffFrames: 2,
    cooldown: 8
  },

  // BOCA (sin cambios)
  MAR:  { highOffset: 0.080, lowOffset: 0.040, minOnFrames: 3, minOffFrames: 2, cooldown: 8 },

  // CEJAS
  BROW: { 
    highOffset: 0.041,  // elevar (antes 0.054)
    lowOffset: 0.030,   // volver a neutral (histeresis)
    minOnFrames: 3,
    minOffFrames: 2,
    cooldown: 10
  }
};

// Suavizado por defecto
const DEFAULT_EMA_ALPHA = 0.35;

// Estado de configuración (mutable)
let CFG = structuredClone(DEFAULT_CFG);
let EMA_ALPHA = DEFAULT_EMA_ALPHA;

// Persistencia
const LS_KEY_CFG = 'vg_cfg';
const LS_KEY_EMA = 'vg_ema';

// ---------- Estado visión ----------
let detector = null;
let stream = null;
let animId = null;
let useVideoFrameCallback = false;

let blinkCount = 0;
let mouthCount = 0;
let browCount  = 0;

let baseEAR = null, baseMAR = null, baseBROW = null;

let earEMA = null, marEMA = null, browEMA = null;

let eyeState   = 'open',   eyeOnFrames = 0,   eyeOffFrames = 0;
let mouthState = 'closed', mouthOnFrames = 0, mouthOffFrames = 0;
let browState  = 'neutral',browOnFrames = 0,  browOffFrames = 0;

let eyeCD = 0, mouthCD = 0, browCD = 0;

const CALIB_FRAMES = 60;
let calibFrames = 0;
let accEAR = 0, accMAR = 0, accBROW = 0;

// Anticrosstalk: suprimir cejas N frames tras cierre de ojo
const SUPPRESS_BROW_FRAMES = 3;
let suppressBrow = 0;

// Rendimiento
const TARGET_FPS = 24;
const FRAME_INTERVAL = 1000 / TARGET_FPS;
let lastInferTime = 0;

const proc = document.createElement('canvas');
const procCtx = proc.getContext('2d', { willReadFrequently: true });
const PROC_W = 640, PROC_H = 360;

// ---------- Utilidades ----------
const clamp01 = (v) => Math.max(0, Math.min(1, v));
function dist(a, b){ const dx=a.x-b.x, dy=a.y-b.y; return Math.hypot(dx,dy); }
function ema(prev, val, a){ return prev==null ? val : (prev + (val - prev) * a); }

const IDX = {
  // Ojos
  L: { left:33, right:133, top:159, bot:145 },
  R: { left:263, right:362, top:386, bot:374 },
  // Boca
  MOUTH: { top:13, bot:14, left:78, right:308 },
  // Cejas
  BROW_L: [70,63,105,66,107],
  BROW_R: [336,296,334,293,300],
  // Referencias
  EYE_L_TOP:159, EYE_R_TOP:386, // (ya no se usan para cejas)
  OUTER_LEFT:33, OUTER_RIGHT:263, INNER_LEFT:133, INNER_RIGHT:362
};

function calcEAR(lm){
  const L=IDX.L,R=IDX.R;
  const l_h=dist(lm[L.top],lm[L.bot]), l_w=dist(lm[L.left],lm[L.right]);
  const r_h=dist(lm[R.top],lm[R.bot]), r_w=dist(lm[R.left],lm[R.right]);
  return ((l_h/(l_w+1e-6)) + (r_h/(r_w+1e-6))) / 2;
}
function calcMAR(lm){
  const M=IDX.MOUTH;
  const h=dist(lm[M.top],lm[M.bot]), w=dist(lm[M.left],lm[M.right]);
  return h/(w+1e-6);
}

/* NUEVO: Cejas vs baseline de comisuras (no párpado)
   - baseline izquierda: promedio y de (33 outer, 133 inner)
   - baseline derecha:   promedio y de (263 outer, 362 inner)
   - normaliza por distancia inter-ocular (33–263)
*/
function calcBrowLift(lm){
  const interOcular = dist(lm[IDX.OUTER_LEFT], lm[IDX.OUTER_RIGHT]) + 1e-6;

  const eyeL_refY = (lm[IDX.OUTER_LEFT].y + lm[IDX.INNER_LEFT].y) / 2;
  const eyeR_refY = (lm[IDX.OUTER_RIGHT].y + lm[IDX.INNER_RIGHT].y) / 2;

  const browL_y = averageY(IDX.BROW_L.map(i=>lm[i]));
  const browR_y = averageY(IDX.BROW_R.map(i=>lm[i]));

  const dL = (eyeL_refY - browL_y) / interOcular;
  const dR = (eyeR_refY - browR_y) / interOcular;
  return (dL + dR)/2;
}
function averageY(points){ return points.reduce((a,p)=>a+p.y,0)/points.length; }

// ---------- Dibujo ----------
function drawLandmarks(lm){
  ctx.lineWidth = 1.5;
  ctx.strokeStyle = '#6cf0ff';
  drawPair(IDX.L.left, IDX.L.right, lm); drawPair(IDX.L.top, IDX.L.bot, lm);
  drawPair(IDX.R.left, IDX.R.right, lm); drawPair(IDX.R.top, IDX.R.bot, lm);
  ctx.strokeStyle = '#7c4dff';
  drawPair(IDX.MOUTH.left, IDX.MOUTH.right, lm); drawPair(IDX.MOUTH.top, IDX.MOUTH.bot, lm);
  ctx.strokeStyle = '#16f2b3';
  drawPolyline(IDX.BROW_L, lm); drawPolyline(IDX.BROW_R, lm);
}
function drawPair(i,j,lm){
  const a=lm[i], b=lm[j];
  ctx.beginPath();
  ctx.moveTo(a.x*canvas.width, a.y*canvas.height);
  ctx.lineTo(b.x*canvas.width, b.y*canvas.height);
  ctx.stroke();
}
function drawPolyline(indices, lm){
  ctx.beginPath();
  const p0 = lm[indices[0]];
  ctx.moveTo(p0.x*canvas.width, p0.y*canvas.height);
  for(let k=1;k<indices.length;k++){
    const p = lm[indices[k]];
    ctx.lineTo(p.x*canvas.width, p.y*canvas.height);
  }
  ctx.stroke();
}

// ---------- UI & lógica ----------
function updateUI(ear, mar, brow){
  earValEl.textContent = ear!=null ? ear.toFixed(3) : '—';
  marValEl.textContent = mar!=null ? mar.toFixed(3) : '—';
  browValEl.textContent= brow!=null ? brow.toFixed(3): '—';

  const earPct = clamp01(((baseEAR ?? 0.25) - (ear ?? 0)) / 0.12);
  const marPct = clamp01(((mar ?? 0) - (baseMAR ?? 0.07)) / 0.20);
  const browPct= clamp01(((brow ?? 0) - (baseBROW ?? 0.20)) / 0.25);

  earBar.style.width  = `${(earPct*100)|0}%`;
  marBar.style.width  = `${(marPct*100)|0}%`;
  browBar.style.width = `${(browPct*100)|0}%`;

  if(baseEAR!=null){
    const earLow  = baseEAR - (+slEarLow.value);
    const earHigh = baseEAR - (+slEarHigh.value);
    earLowEl.textContent  = earLow.toFixed(3);
    earHighEl.textContent = earHigh.toFixed(3);
  }
  blinkCountEl.textContent = blinkCount;
  mouthCountEl.textContent = mouthCount;
  browCountEl.textContent  = browCount;
}

function flashDot(cls){
  statusDot.classList.remove('status-on','status-warn','status-bad');
  statusDot.classList.add(cls);
  setTimeout(()=> statusDot.classList.remove(cls), 120);
}

function accumulateCalibration(ear, mar, brow){
  if(calibFrames >= CALIB_FRAMES) return;
  accEAR += ear; accMAR += mar; accBROW += brow; calibFrames++;
  if(calibFrames === CALIB_FRAMES){
    baseEAR  = accEAR / CALIB_FRAMES;
    baseMAR  = accMAR / CALIB_FRAMES;
    baseBROW = accBROW / CALIB_FRAMES;
    earBaseEl.textContent  = baseEAR.toFixed(3);
    marBaseEl.textContent  = baseMAR.toFixed(3);
    browBaseEl.textContent = baseBROW.toFixed(3);
    flashDot('status-on');
  }
}

function eventLogic(){
  if(baseEAR==null || baseMAR==null || baseBROW==null) return;

  const earLow  = baseEAR - CFG.EAR.lowOffset;   // activar (cerrado)
  const earHigh = baseEAR - CFG.EAR.highOffset;  // desactivar (abierto)
  const marHigh = baseMAR + CFG.MAR.highOffset;  // abrir
  const marLow  = baseMAR + CFG.MAR.lowOffset;   // cerrar
  const browHigh= baseBROW+ CFG.BROW.highOffset; // elevar
  const browLow = baseBROW+ CFG.BROW.lowOffset;  // volver

  // --- OJOS: transición closed->open = blink ---
  if(earEMA < earLow){ eyeOnFrames++; eyeOffFrames = 0; suppressBrow = Math.max(suppressBrow, SUPPRESS_BROW_FRAMES); }
  else if(earEMA > earHigh){ eyeOffFrames++; eyeOnFrames = 0; }

  if(eyeState === 'open'){
    if(eyeOnFrames >= CFG.EAR.minOnFrames && eyeCD<=0){
      eyeState = 'closed';
    }
  }else{
    if(eyeOffFrames >= CFG.EAR.minOffFrames){
      if(eyeCD<=0){ blinkCount++; flashDot('status-warn'); eyeCD = CFG.EAR.cooldown; }
      eyeState = 'open';
    }
  }

  // --- BOCA ---
  if(marEMA > marHigh){ mouthOnFrames++; mouthOffFrames = 0; }
  else if(marEMA < marLow){ mouthOffFrames++; mouthOnFrames = 0; }

  if(mouthState === 'closed'){
    if(mouthOnFrames >= CFG.MAR.minOnFrames && mouthCD<=0){
      mouthState = 'open'; mouthCount++; flashDot('status-on'); mouthCD = CFG.MAR.cooldown;
    }
  }else{
    if(mouthOffFrames >= CFG.MAR.minOffFrames) mouthState = 'closed';
  }

  // --- CEJAS (suprimidas si hay parpadeo activo) ---
  if(suppressBrow > 0){
    // mientras dure la supresión, no acumulamos "on" para cejas
    if(browEMA < browLow){ browOffFrames++; browOnFrames = 0; } // sí dejamos volver a neutral
    suppressBrow--;
  }else{
    if(browEMA > browHigh){ browOnFrames++; browOffFrames = 0; }
    else if(browEMA < browLow){ browOffFrames++; browOnFrames = 0; }
  }

  if(browState === 'neutral'){
    if(browOnFrames >= CFG.BROW.minOnFrames && browCD<=0){
      browState = 'raised'; browCount++; flashDot('status-on'); browCD = CFG.BROW.cooldown;
    }
  }else{
    if(browOffFrames >= CFG.BROW.minOffFrames) browState = 'neutral';
  }

  if(eyeCD>0) eyeCD--; if(mouthCD>0) mouthCD--; if(browCD>0) browCD--;
}

// ---------- Inferencia ----------
async function inferOnce(nowMs){
  if (nowMs - lastInferTime < FRAME_INTERVAL) return;
  lastInferTime = nowMs;
  if(video.readyState < 2) return;

  if(canvas.width !== video.videoWidth || canvas.height !== video.videoHeight){
    canvas.width  = video.videoWidth;
    canvas.height = video.videoHeight;
  }
  if(proc.width !== PROC_W || proc.height !== PROC_H){
    proc.width = PROC_W; proc.height = PROC_H;
  }
  procCtx.drawImage(video, 0, 0, PROC_W, PROC_H);
  ctx.clearRect(0,0,canvas.width, canvas.height);

  // SIN espejo: flipHorizontal:false
  const faces = await detector.estimateFaces(proc, { flipHorizontal: false });
  if(!faces || faces.length === 0){
    statusDot.classList.add('status-bad');
    updateUI(null,null,null);
    return;
  }
  statusDot.classList.remove('status-bad');

  // Cara más grande
  let face = faces[0];
  if(faces.length > 1){
    face = faces.reduce((best, f)=>{
      const bb = f.box;
      const area = (bb.xMax - bb.xMin) * (bb.yMax - bb.yMin);
      if(!best._area || area > best._area){ f._area = area; return f; }
      return best;
    }, faces[0]);
  }

  const lmPx = face.keypoints ?? [];
  if(lmPx.length < 468){ updateUI(null,null,null); return; }

  // Normaliza a 0..1 respecto al frame de inferencia
  const lm = lmPx.map(p => ({ x: p.x/PROC_W, y: p.y/PROC_H }));

  // Métricas crudas
  const ear  = calcEAR(lm);
  const mar  = calcMAR(lm);
  const brow = calcBrowLift(lm);

  // EMA suavizado (ajustable)
  earEMA  = ema(earEMA,  ear,  EMA_ALPHA);
  marEMA  = ema(marEMA,  mar,  EMA_ALPHA);
  browEMA = ema(browEMA, brow, EMA_ALPHA);

  // Calibración primeras ~2 s
  if(calibFrames < CALIB_FRAMES){
    accumulateCalibration(earEMA, marEMA, browEMA);
  }

  // Dibujo overlay
  ctx.globalAlpha = .95;
  drawLandmarks(lm);
  ctx.globalAlpha = 1;

  // Eventos + UI
  eventLogic();
  updateUI(earEMA, marEMA, browEMA);
}

function loopRaf(){ animId = requestAnimationFrame(loopRaf); inferOnce(performance.now()); }
function loopVideoFrameCallback(now){ inferOnce(now); if(!video.paused && !video.ended){ video.requestVideoFrameCallback(loopVideoFrameCallback); }}

// ---------- Ciclo de vida ----------
async function start(){
  try{
    btnStart.disabled = true;

    if(!window.faceLandmarksDetection || !faceLandmarksDetection.SupportedModels){
      throw new Error('face-landmarks-detection no cargó. Revisa el <script> del CDN.');
    }
    await tf.setBackend('webgl'); await tf.ready();

    const model = faceLandmarksDetection.SupportedModels.MediaPipeFaceMesh;
    detector = await faceLandmarksDetection.createDetector(model, { runtime:'tfjs', refineLandmarks:false, maxFaces:1 });

    stream = await navigator.mediaDevices.getUserMedia({
      video: { facingMode:'user', width:{ideal:1280}, height:{ideal:720}, frameRate:{ideal:TARGET_FPS, max:TARGET_FPS} },
      audio:false
    });
    video.srcObject = stream;

    // Reset totales
    blinkCount = mouthCount = browCount = 0;
    calibFrames = 0; accEAR = accMAR = accBROW = 0;
    baseEAR = baseMAR = baseBROW = null;

    earEMA = marEMA = browEMA = null;
    eyeState='open'; mouthState='closed'; browState='neutral';
    eyeOnFrames=eyeOffFrames=mouthOnFrames=mouthOffFrames=browOnFrames=browOffFrames=0;
    eyeCD = mouthCD = browCD = 0;
    suppressBrow = 0;

    earBaseEl.textContent = marBaseEl.textContent = browBaseEl.textContent = '—';
    earLowEl.textContent = earHighEl.textContent = '—';

    btnStop.disabled = false;
    await video.play();
    statusDot.classList.add('status-on');

    useVideoFrameCallback = typeof video.requestVideoFrameCallback === 'function';
    if(useVideoFrameCallback) video.requestVideoFrameCallback(loopVideoFrameCallback);
    else animId = requestAnimationFrame(loopRaf);
  }catch(err){
    console.error(err);
    alert('No se pudo iniciar: ' + err.message);
    btnStart.disabled = false; btnStop.disabled = true;
  }
}

function stop(){
  try{
    if(animId) cancelAnimationFrame(animId);
    animId = null;
    if(stream){ stream.getTracks().forEach(t => t.stop()); stream = null; }
    ctx.clearRect(0,0,canvas.width, canvas.height);
    statusDot.classList.remove('status-on','status-warn','status-bad');
    btnStart.disabled = false; btnStop.disabled = true;
  }catch(err){ console.error(err); }
}

// ---------- Sliders: cargar, mostrar, guardar ----------

// Pone valores de CFG en sliders (al cargar/resetear)
function populateSlidersFromCfg(){
  slEarLow.value     = CFG.EAR.lowOffset;
  slEarHigh.value    = CFG.EAR.highOffset;
  slEarFrames.value  = CFG.EAR.minOnFrames;

  slEMA.value        = EMA_ALPHA;

  slBrowHigh.value   = CFG.BROW.highOffset;
  slBrowFrames.value = CFG.BROW.minOnFrames;

  updateLabelsAndThresholds();
}

// Actualiza etiquetas y umbrales (no toca valores)
function updateLabelsAndThresholds(){
  lblEarLow.textContent     = (+slEarLow.value).toFixed(3);
  lblEarHigh.textContent    = (+slEarHigh.value).toFixed(3);
  lblEarFrames.textContent  = slEarFrames.value;
  lblEMA.textContent        = (+slEMA.value).toFixed(2);

  lblBrowHigh.textContent   = (+slBrowHigh.value).toFixed(3);
  lblBrowFrames.textContent = slBrowFrames.value;

  if(baseEAR != null){
    const earLow  = baseEAR - (+slEarLow.value);
    const earHigh = baseEAR - (+slEarHigh.value);
    earLowEl.textContent  = earLow.toFixed(3);
    earHighEl.textContent = earHigh.toFixed(3);
  }
}

// Lee sliders → CFG/EMA (runtime) y valida histeresis de ojos
function readUIToCfg(){
  let low  = +slEarLow.value;
  let high = +slEarHigh.value;

  // Validación: para ojos, highOffset debe ser < lowOffset
  if(high >= low - 0.002){
    high = Math.max(0.010, low - 0.002);
    slEarHigh.value = high;
  }

  CFG.EAR.lowOffset    = low;
  CFG.EAR.highOffset   = high;
  CFG.EAR.minOnFrames  = +slEarFrames.value;

  EMA_ALPHA            = +slEMA.value;

  CFG.BROW.highOffset  = +slBrowHigh.value;
  CFG.BROW.minOnFrames = +slBrowFrames.value;
}

// Guardar en localStorage
function saveCfg(){
  readUIToCfg();
  localStorage.setItem(LS_KEY_CFG, JSON.stringify(CFG));
  localStorage.setItem(LS_KEY_EMA, JSON.stringify(EMA_ALPHA));
  flashDot('status-on');
}

// Restablecer a defaults
function resetCfg(){
  CFG = structuredClone(DEFAULT_CFG);
  EMA_ALPHA = DEFAULT_EMA_ALPHA;
  localStorage.removeItem(LS_KEY_CFG);
  localStorage.removeItem(LS_KEY_EMA);
  populateSlidersFromCfg();
  readUIToCfg();
  flashDot('status-warn');
}

// Cargar al inicio
function loadCfg(){
  try{
    const j = localStorage.getItem(LS_KEY_CFG);
    const a = localStorage.getItem(LS_KEY_EMA);
    if(j) CFG = Object.assign(structuredClone(DEFAULT_CFG), JSON.parse(j));
    if(a) EMA_ALPHA = JSON.parse(a);
  }catch{}
  populateSlidersFromCfg();
  readUIToCfg();
}

// Eventos sliders (interactivos en vivo)
[slEarLow, slEarHigh, slEarFrames, slEMA, slBrowHigh, slBrowFrames].forEach(inp=>{
  inp.addEventListener('input', ()=>{
    readUIToCfg();
    updateLabelsAndThresholds();
  });
});
btnSave.addEventListener('click', saveCfg);
btnReset.addEventListener('click', resetCfg);

// Wire
btnStart.addEventListener('click', start);
btnStop.addEventListener('click', stop);
document.addEventListener('visibilitychange', () => { if(document.hidden) stop(); });

// Init
loadCfg();
