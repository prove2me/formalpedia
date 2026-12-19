-- Prove2me | Theorems.hex_ce.hex_b7.Thm_ChoresWMMS_alpha_lower_piece_2_0
-- name    : ChoresWMMS.alpha_lower_piece_2_0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:54:04.313138+00:00
-- url     : https://prove2.me/theorems/ceb7d687-2495-576d-b1da-f1d3167aaeef
-- title:
--   $\alpha(\rho,r)\ge 4.1242$ for $\rho\in[\frac{724420441}{655360000},\frac{36313967}{32768000}]$ (Lemma 4.1, piece 3.1)
-- statement:
--   This is one of three sub-pieces of the third range piece of the lower bound $\alpha^\star\ge4.1242$ (Lemma 4.1).
--
--   For $1<\rho<r$ with $\rho$ in the range $[\frac{724420441}{655360000},\,\frac{36313967}{32768000}]$,
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}\;\ge\;4.1242 .
--   $$
--
--   The three pieces cover $(1,4.1242]$. They are proved separately only because the certified interval partition is too large for a single proof file. Together with the trivial case $\rho>4.1242$ (where $\alpha(\rho,r)>\rho$), they give $\alpha(\rho,r)\ge4.1242$ for all $1<\rho<r$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4, eq. (3) and Lemma 4.1, p. 4; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

theorem alpha_lower_piece_2_0 : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (724420441/655360000 : ℝ) ≤ ρ → ρ ≤ (36313967/32768000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by sorry

end ChoresWMMS
