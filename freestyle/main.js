// ─── BigInt utilities ────────────────────────────────────────────────────────

function bigPow(base, exp) {
  if (exp === 0) return 1n;
  let result = 1n;
  let b = BigInt(base);
  let e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) result *= b;
    b *= b;
    e >>= 1n;
  }
  return result;
}

function bigAbs(n) { return n < 0n ? -n : n; }

function bigGcd(a, b) {
  a = bigAbs(a); b = bigAbs(b);
  while (b > 0n) { [a, b] = [b, a % b]; }
  return a;
}

function digitCount(n) {
  const s = n.toString();
  return s.startsWith('-') ? s.length - 1 : s.length;
}

function fmtFull(n) { return n.toString(); }

function fmtShort(n, maxLen = 16) {
  const s = n.toString();
  if (s.length <= maxLen) return s;
  const neg = s.startsWith('-');
  const digits = neg ? s.slice(1) : s;
  const prefix = neg ? '-' : '';
  const half = Math.floor((maxLen - 2) / 2);
  return `${prefix}${digits.slice(0, half)}…${digits.slice(-half)}`;
}

function fmtSummary(n, maxLen = 12) {
  const s = n.toString();
  if (s.length <= maxLen) return { text: s, isLong: false };
  return { text: fmtShort(n, maxLen) + ` [${digitCount(n)}d]`, isLong: true };
}

// ─── Core computation ─────────────────────────────────────────────────────────
//
// steps: array of { mul: number, div: number }
// A: integer multiplier
//
// M = product of all step.mul
// D = product of all step.div
// n = number of steps
//
// b = D - M * A^n
//
// start = sum over i in 0..n-1 of:
//   A^(n-1-i) * M * (d_1 * d_2 * ... * d_i) / (m_1 * m_2 * ... * m_i)
//   (where the i=0 term has empty products = 1)
//
// We compute start as a rational number (numerNum / denNum) using BigInt,
// then verify it's an integer.

function computeFreestyle(A, steps, reduce) {
  const n = steps.length;
  const bigA = BigInt(A);

  // M and D as BigInt products
  let M = 1n;
  let D = 1n;
  for (const s of steps) {
    M *= BigInt(s.mul);
    D *= BigInt(s.div);
  }

  const An = bigPow(A, n);
  const b = D - M * An;

  // Compute start as a fraction: accumulate numerator and denominator
  // term i: A^(n-1-i) * M * (d_1*...*d_i) / (m_1*...*m_i)
  // We build cumDiv and cumMul incrementally.
  // To stay in BigInt, we track as num/den and reduce after each term.

  let startNum = 0n;
  let startDen = 1n;

  let cumDivNum = 1n; // numerator of (d_1 * ... * d_i)
  let cumMulNum = 1n; // denominator of same (m_1 * ... * m_i)

  for (let i = 0; i < n; i++) {
    // term = A^(n-1-i) * M * cumDivNum / cumMulNum
    const termNum = bigPow(A, n - 1 - i) * M * cumDivNum;
    const termDen = cumMulNum;

    // add term to running fraction: startNum/startDen + termNum/termDen
    startNum = startNum * termDen + termNum * startDen;
    startDen = startDen * termDen;

    // reduce the fraction
    const g = bigGcd(bigAbs(startNum), startDen);
    startNum /= g;
    startDen /= g;

    // update cumulative products for next term
    if (i < n - 1) {
      cumDivNum *= BigInt(steps[i].div);
      cumMulNum *= BigInt(steps[i].mul);
      const g2 = bigGcd(cumDivNum, cumMulNum);
      cumDivNum /= g2;
      cumMulNum /= g2;
    }
  }

  if (bigAbs(startDen) !== 1n) {
    throw new Error(
      `Starting number is not an integer (got ${startNum}/${startDen}). ` +
      `Check that your step multipliers and divisors are compatible.`
    );
  }

  // If denominator is -1, flip sign of numerator
  let start = startDen === -1n ? -startNum : startNum;

  // bDisplay for op labels
  const bDisplay = fmtShort(b, 10);

  // Build cycle steps
  const cycleSteps = buildCycle(bigA, b, start, steps, bDisplay);

  // GCD reduction: odd inputs are start + every div-step output (except last which === start)
  let gcdUsed = 1n;
  if (reduce) {
    const oddInputs = [start, ...cycleSteps
      .filter(s => s.type === 'div')
      .slice(0, -1)
      .map(s => s.val)
    ];
    let g = 0n;
    for (const v of oddInputs) {
      g = g === 0n ? bigAbs(v) : bigGcd(g, bigAbs(v));
      if (g === 1n) break;
    }
    if (g === 0n) g = bigAbs(start);

    if (g > 1n && b % g === 0n) {
      start = start / g;
      const newB = b / g;
      gcdUsed = g;
      const newBDisplay = fmtShort(newB, 10);
      return {
        start, b: newB, A, n, M, D, gcdUsed,
        steps,
        cycleSteps: buildCycle(bigA, newB, start, steps, newBDisplay),
      };
    }
  }

  return { start, b, A, n, M, D, gcdUsed, steps, cycleSteps };
}

function buildCycle(bigA, b, start, steps, bDisplay) {
  const cycle = [];
  let cur = start;

  for (let i = 0; i < steps.length; i++) {
    const s = steps[i];

    // apply Ax + b  (cur is the odd input going in)
    cur = bigA * cur + b;
    cycle.push({ val: cur, type: 'ax+b', op: `× ${bigA} + ${bDisplay}` });

    // multiply
    cur = cur * BigInt(s.mul);
    cycle.push({ val: cur, type: 'mul', op: `× ${s.mul}` });

    // divide — result of this step is the next odd input
    cur = cur / BigInt(s.div);
    cycle.push({ val: cur, type: 'div', op: `÷ ${s.div}` });
  }

  return cycle;
}

// ─── State ───────────────────────────────────────────────────────────────────

// Default: example from spec (mul:5,div:2), (mul:3,div:2), (mul:7,div:5)
let steps = [
  { mul: 5, div: 2 },
  { mul: 3, div: 2 },
  { mul: 7, div: 5 },
];
let editingIndex = null;

// ─── DOM helpers ─────────────────────────────────────────────────────────────

function qs(sel) { return document.querySelector(sel); }

function showError(msg) { qs('#error-msg').textContent = msg; }
function clearError() { showError(''); }

// ─── Render tags ─────────────────────────────────────────────────────────────

function renderTags() {
  const container = qs('#sequence-tags');
  container.innerHTML = '';

  steps.forEach((step, i) => {
    const tag = document.createElement('div');
    tag.className = 'seq-tag';

    if (editingIndex === i) {
      tag.classList.add('is-editing');
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <span class="seq-tag__label">×</span>
        <input class="seq-tag__edit-input" type="number" id="edit-mul-${i}" value="${step.mul}" min="1" step="1" style="width:60px;" />
        <span class="seq-tag__sep">÷</span>
        <input class="seq-tag__edit-input" type="number" id="edit-div-${i}" value="${step.div}" min="1" step="1" style="width:60px;" />
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;

      const commitEdit = () => {
        const m = parseInt(qs(`#edit-mul-${i}`).value, 10);
        const d = parseInt(qs(`#edit-div-${i}`).value, 10);
        if (!isNaN(m) && m !== 0 && !isNaN(d) && d !== 0) {
          steps[i] = { mul: m, div: d };
        }
        editingIndex = null;
        renderTags();
      };

      tag.querySelectorAll('.seq-tag__edit-input').forEach(inp => {
        inp.addEventListener('blur', e => {
          // Only commit when focus leaves both inputs
          setTimeout(() => {
            if (!tag.contains(document.activeElement)) commitEdit();
          }, 50);
        });
        inp.addEventListener('keydown', e => {
          if (e.key === 'Enter') commitEdit();
          if (e.key === 'Escape') { editingIndex = null; renderTags(); }
        });
      });

      requestAnimationFrame(() => {
        const first = tag.querySelector('.seq-tag__edit-input');
        if (first) { first.focus(); first.select(); }
      });

    } else {
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <span class="seq-tag__mul">× ${step.mul}</span>
        <span class="seq-tag__sep">÷</span>
        <span class="seq-tag__div seq-tag__val">${step.div}</span>
        <span class="seq-tag__edit-hint">click to edit</span>
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;

      tag.querySelector('.seq-tag__mul').addEventListener('click', () => { editingIndex = i; renderTags(); });
      tag.querySelector('.seq-tag__div').addEventListener('click', () => { editingIndex = i; renderTags(); });
      tag.querySelector('.seq-tag__edit-hint').addEventListener('click', () => { editingIndex = i; renderTags(); });
    }

    tag.querySelector('.seq-tag__remove').addEventListener('click', e => {
      e.stopPropagation();
      editingIndex = null;
      steps.splice(i, 1);
      renderTags();
    });

    container.appendChild(tag);
  });
}

// ─── Summary banner ───────────────────────────────────────────────────────────

function renderSummary({ A, b, start }) {
  const el = qs('#cycle-summary');
  const bFmt = fmtSummary(b, 14);
  const startFmt = fmtSummary(start, 14);

  const bAttr = bFmt.isLong
    ? `data-full="${escapeAttr(fmtFull(b))}" data-label="b · ${digitCount(b)} digits"` : '';
  const startAttr = startFmt.isLong
    ? `data-full="${escapeAttr(fmtFull(start))}" data-label="start · ${digitCount(start)} digits"` : '';

  el.innerHTML = `
    <div class="summary-title">The Collatz algorithm for your loop is:</div>
    <ul class="summary-rules">
      <li>Multiply by <span class="summary-val">${A}</span> and add <span class="summary-val summary-val-b ${bFmt.isLong ? 'is-long' : ''}" ${bAttr}>${escapeHtml(bFmt.text)}</span> when the number is odd</li>
      <li>Then apply the multiply and divide step for that iteration</li>
      <li>The cycle starts at <span class="summary-val summary-val-start ${startFmt.isLong ? 'is-long' : ''}" ${startAttr}>${escapeHtml(startFmt.text)}</span></li>
    </ul>
  `;
}

// ─── Detail table ─────────────────────────────────────────────────────────────

function renderDetailTable(cycleSteps, start) {
  const tbody = qs('#detail-tbody');
  tbody.innerHTML = '';
  const lastIdx = cycleSteps.length - 1;

  // Add start row manually (the value feeding into the first Ax+b)
  const startFull = fmtFull(start);
  const startDigits = digitCount(start);
  const startLong = startFull.length > 30;
  const startFullAttr = startLong
    ? `data-full="${escapeAttr(startFull)}" data-label="Start · ${startDigits} digits"` : '';
  const startDisplay = startLong ? startFull.slice(0,14) + '…' + startFull.slice(-8) : startFull;

  const startRow = document.createElement('tr');
  startRow.innerHTML = `
    <td class="td-index">0</td>
    <td class="td-op-start">start</td>
    <td class="td-val td-val--start" ${startFullAttr}>${escapeHtml(startDisplay)}</td>
    <td class="td-digits">${startDigits}</td>
  `;
  tbody.appendChild(startRow);

  cycleSteps.forEach((step, idx) => {
    const full = fmtFull(step.val);
    const digits = digitCount(step.val);
    const isLong = full.length > 30;

    const opClass = step.type === 'ax+b' ? 'td-op-odd'
                  :                        'td-op-even';

    // Colour: last div output → purple (closes cycle), other div outputs → orange
    // (those feed into the next Ax+b), ax+b and mul rows → white
    const isLastDiv = step.type === 'div' && idx === lastIdx;
    const isOtherDiv = step.type === 'div' && idx !== lastIdx;
    const valClass = isLastDiv  ? 'td-val td-val--start'
                   : isOtherDiv ? 'td-val td-val--odd'
                   :              'td-val';

    const displayVal = isLong ? full.slice(0,14) + '…' + full.slice(-8) : full;
    const fullAttr = isLong
      ? `data-full="${escapeAttr(full)}" data-label="Step ${idx + 1} · ${digits} digits"` : '';

    const tr = document.createElement('tr');
    tr.innerHTML = `
      <td class="td-index">${idx + 1}</td>
      <td class="${opClass}">${escapeHtml(step.op)}</td>
      <td class="${valClass}" ${fullAttr}>${escapeHtml(displayVal)}</td>
      <td class="td-digits">${digits}</td>
    `;
    tbody.appendChild(tr);
  });
}

// ─── Tooltip ─────────────────────────────────────────────────────────────────

function initTooltip() {
  const tooltip = qs('#num-tooltip');
  const closeBtn = tooltip.querySelector('.num-tooltip__close');
  let pinned = false;
  let currentTarget = null;

  function showFor(target, e) {
    tooltip.querySelector('.num-tooltip__label').textContent = target.dataset.label || 'Full value';
    tooltip.querySelector('.num-tooltip__full').textContent = target.dataset.full;
    tooltip.classList.add('visible');
    if (e) positionTooltip(e, tooltip);
  }

  function hide() { if (!pinned) { tooltip.classList.remove('visible'); currentTarget = null; } }

  function pin(target, e) {
    pinned = true; currentTarget = target;
    showFor(target, e);
    tooltip.classList.add('pinned');
  }

  function unpin() {
    pinned = false;
    tooltip.classList.remove('pinned', 'visible');
    currentTarget = null;
  }

  document.addEventListener('mousemove', e => {
    if (pinned) return;
    const target = e.target.closest('[data-full]');
    if (target) { currentTarget = target; showFor(target, e); }
    else hide();
  });

  document.addEventListener('click', e => {
    if (e.target.closest('.num-tooltip__close')) { unpin(); return; }
    const target = e.target.closest('[data-full]');
    if (target) {
      if (pinned && currentTarget === target) unpin();
      else pin(target, e);
      return;
    }
    if (pinned) unpin();
  });

  closeBtn.addEventListener('click', unpin);
  document.addEventListener('scroll', () => { if (!pinned) hide(); }, { passive: true });
}

function positionTooltip(e, tooltip) {
  const pad = 16;
  const tw = Math.min(tooltip.offsetWidth || 340, window.innerWidth - pad * 2);
  const th = tooltip.offsetHeight || 120;
  let x = e.clientX + pad;
  let y = e.clientY + pad;
  if (x + tw > window.innerWidth - pad) x = Math.max(pad, e.clientX - tw - pad);
  if (y + th > window.innerHeight - pad) y = Math.max(pad, e.clientY - th - pad);
  tooltip.style.left = x + 'px';
  tooltip.style.top  = y + 'px';
}

// ─── Escape helpers ───────────────────────────────────────────────────────────

function escapeAttr(s) {
  return s.replace(/&/g,'&amp;').replace(/"/g,'&quot;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}
function escapeHtml(s) {
  return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

// ─── Compute ──────────────────────────────────────────────────────────────────

function compute() {
  clearError();

  const A = parseInt(qs('#multiplier').value, 10);
  if (isNaN(A) || A === 0) { showError('A must be a non-zero integer.'); return; }
  if (steps.length === 0) { showError('Add at least one step.'); return; }

  const reduce = qs('#reduce-checkbox').checked;

  let result;
  try {
    result = computeFreestyle(A, steps, reduce);
  } catch (err) {
    showError(err.message);
    return;
  }

  const { b, start, cycleSteps } = result;

  // Update formula display
  const emptyA = qs('#empty-A');
  const emptyB = qs('#empty-B');
  if (emptyA) emptyA.textContent = A;
  if (emptyB) {
    const bFull = fmtFull(b);
    const bShort = fmtShort(b, 10);
    emptyB.textContent = bShort;
    if (bFull !== bShort) {
      emptyB.dataset.full = bFull;
      emptyB.dataset.label = `b · ${digitCount(b)} digits`;
      emptyB.classList.add('is-long');
    } else {
      delete emptyB.dataset.full;
      delete emptyB.dataset.label;
      emptyB.classList.remove('is-long');
    }
  }

  qs('#results-empty').hidden = true;
  qs('#results-content').hidden = false;

  renderSummary(result);
  renderDetailTable(cycleSteps, start);
}

// ─── Init ─────────────────────────────────────────────────────────────────────

function init() {
  // Theme
  const themeBtns = document.querySelectorAll('.theme-btn');
  const savedTheme = localStorage.getItem('cl-theme') || 'dark';
  document.documentElement.dataset.theme = savedTheme;
  themeBtns.forEach(btn => {
    btn.classList.toggle('active', btn.dataset.theme === savedTheme);
    btn.addEventListener('click', () => {
      const t = btn.dataset.theme;
      document.documentElement.dataset.theme = t;
      localStorage.setItem('cl-theme', t);
      themeBtns.forEach(b => b.classList.toggle('active', b.dataset.theme === t));
    });
  });

  // Add step
  function addStep() {
    const mulInp = qs('#new-mul');
    const divInp = qs('#new-div');
    const m = parseInt(mulInp.value, 10);
    const d = parseInt(divInp.value, 10);
    if (isNaN(m) || m === 0) { showError('Multiply value must be a non-zero integer.'); return; }
    if (isNaN(d) || d === 0) { showError('Divide value must be a non-zero integer.'); return; }
    clearError();
    editingIndex = null;
    steps.push({ mul: m, div: d });
    renderTags();
    mulInp.value = '1';
    divInp.value = '1';
    mulInp.focus();
  }

  qs('#add-btn').addEventListener('click', addStep);
  [qs('#new-mul'), qs('#new-div')].forEach(inp => {
    inp.addEventListener('keydown', e => { if (e.key === 'Enter') addStep(); });
  });

  // Multiplier steppers
  qs('#increment').addEventListener('click', () => {
    const inp = qs('#multiplier');
    const v = parseInt(inp.value, 10) || 0;
    inp.value = v === -1 ? 1 : v + 1;
  });
  qs('#decrement').addEventListener('click', () => {
    const inp = qs('#multiplier');
    const v = parseInt(inp.value, 10) || 0;
    inp.value = v === 1 ? -1 : v - 1;
  });

  qs('#compute-btn').addEventListener('click', compute);
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') compute();
  });

  initTooltip();
  renderTags();
  compute();
}

document.addEventListener('DOMContentLoaded', init);
