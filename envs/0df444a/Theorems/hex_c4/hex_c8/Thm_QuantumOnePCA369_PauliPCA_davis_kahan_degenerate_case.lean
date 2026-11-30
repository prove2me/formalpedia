-- Prove2me | Theorems.hex_c4.hex_c8.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_degenerate_case
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_degenerate_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:17:11.142329+00:00
-- url     : https://prove2.me/theorems/c4c80d8d-eb57-5e4e-b6d4-38ffae1aeeea
-- title:
--   Degenerate case of Lemma 4.1: RHS $\ge1-x+x^2\ge3/4$
-- statement:
--   Let $0<\Delta\le\lambda$, let $x\in[0,1]$, and let $e\ge\Delta x$. Then
--
--   $$\frac\lambda\Delta(1-x)+\frac{e^2}{\Delta^2}\ \ge\ 1-x+x^2\ \ge\ \frac34 .$$
--
--   This is the degenerate case $\hat\sigma=0$ in the proof of Lemma 4.1. There $x=\|\Pi\psi\|^2$, so $1-x=\|(I-\Pi)\psi\|^2$ for the unit vector $\psi$, and $e=\|\xi\|_\infty\ge\lambda\|\Pi\psi\|^2\ge\Delta x$. The right-hand side of Lemma 4.1 is then bounded below by an absolute constant, so the infidelity bound holds trivially (after adjusting constants). The constant $3/4$ sharpens the paper's $1/4$, since $1-x+x^2\ge3/4$ on $[0,1]$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Similarly if $\hat\sigma=0$, then $\|\xi\|_\infty=\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2\ge\Delta\|\Pi|\psi\rangle\|_2^2$. So the bound becomes vacuous, as $\frac\lambda\Delta\|(I-\Pi)|\psi\rangle\|_2^2+\frac{\|\xi\|^2_\infty}{\Delta^2}\ge1-\|\Pi|\psi\rangle\|_2^2+\|\Pi|\psi\rangle\|_2^4\ge1/4$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_degenerate_case :
    ∀ (lam Δ e x : ℝ), 0 < Δ → Δ ≤ lam → 0 ≤ x → x ≤ 1 → Δ * x ≤ e → 1 - x + x ^ 2 ≤ lam / Δ * (1 - x) + e ^ 2 / Δ ^ 2 ∧ (3 : ℝ) / 4 ≤ 1 - x + x ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
