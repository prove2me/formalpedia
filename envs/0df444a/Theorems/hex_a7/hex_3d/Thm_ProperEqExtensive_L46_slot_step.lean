-- Prove2me | Theorems.hex_a7.hex_3d.Thm_ProperEqExtensive_L46_slot_step
-- name    : ProperEqExtensive.L46.slot_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:45:59.600487+00:00
-- url     : https://prove2.me/theorems/a73d4ecd-e2b3-575e-b3e7-a45c2c3b0020
-- title:
--   Slot spacing step in the proof of Lemma 4.6
-- statement:
--   Let $N,d\ge1$ be integers and $\varepsilon,\hat\varepsilon\ge0$ with
--
--   $$\hat\varepsilon\le\frac{\varepsilon}{8N^2d}.$$
--
--   Suppose two nonnegative quantities $a=\lambda^*(s)$ and $b=\lambda^*(s')$ are sandwiched by sequence-form masses $X=x^*[\sigma]$ and $Y=x^*[\sigma']\ge0$ as
--
--   $$a\le 2X,\qquad \frac{Y}{4N^2d}\le b,$$
--
--   and $X\le\hat\varepsilon\,Y$, which is the $\hat\varepsilon$-sequentially proper condition between $\sigma$ and $\sigma'$. Then
--
--   $$a\le\varepsilon\, b .$$
--
--   This is the final step of the proof of Lemma 4.6. Each probability $\lambda^*(s)$ lies in a multiplicative slot of width $8N^2d$ around $x^*[\sigma]$, so choosing $\hat\varepsilon\le\varepsilon/(8N^2d)$ makes the slots of differently valued vertices $\varepsilon$ apart. That gives the $\varepsilon$-proper best response condition $\lambda^*(s)\le\varepsilon\lambda^*(s')$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.6, p. 12 (PDF p. 15): chain x*[σ]/(4N²d) ≤ … ≤ λ*(s) ≤ 2x*[σ] and 'setting ε̂ ≤ ε/(8N²d)'.

import Mathlib

namespace ProperEqExtensive.L46

theorem slot_step (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε εh a b X Y : ℝ) (hY : 0 ≤ Y) (hεh : 0 ≤ εh) (ha : a ≤ 2 * X) (hb : Y / (4 * (N : ℝ) ^ 2 * d) ≤ b) (hXY : X ≤ εh * Y) (hεε : εh ≤ ε / (8 * (N : ℝ) ^ 2 * d)) : a ≤ ε * b := by sorry

end ProperEqExtensive.L46
