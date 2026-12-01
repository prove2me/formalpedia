-- Prove2me | Theorems.hex_a3.hex_9a.Thm_MLLangevin_ConvexA1_cost_le_a1
-- name    : MLLangevin.ConvexA1.cost_le_a1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:26:03.655038+00:00
-- url     : https://prove2.me/theorems/a39a055f-090a-54f9-b0d1-d4e68a6aae5a
-- title:
--   Cost of the $\mathfrak a=1$ multilevel schedule: $\mathcal C\le\frac52 K\gamma_0^{-1}R^3$
-- statement:
--   Let $R\ge 1$ be an integer, $\gamma_0>0$ a coarse step and $K\ge0$. Consider the multilevel horizons of the case $\mathfrak a=1$,
--   $$T_r=K\,R^2\,2^{-r},\qquad r=0,1,\dots,R,$$
--   and the steps $\gamma_r=\gamma_0 2^{-r}$. The cost of the multilevel occupation measure, i.e. the number of simulated Euler steps
--   $$\mathcal C=\frac{T_0}{\gamma_0}+\sum_{r=1}^{R}\Big(\frac{T_r}{\gamma_r}+\frac{T_r}{\gamma_{r-1}}\Big),$$
--   satisfies
--   $$\mathcal C\le \frac52\,\frac{K}{\gamma_0}\,R^3 .$$
--
--   Indeed each correcting level costs exactly $\frac32 K R^2/\gamma_0$, so $\mathcal C=\frac{K R^2}{\gamma_0}\big(1+\frac32R\big)$, and $1+\frac32R\le\frac52R$ for $R\ge1$. With $K=\Upsilon_1^2\log(\gamma_0^{-1})\alpha^{-1}\varepsilon^{-2}$ this is the cost bound (14) of Theorem 2.2 (the constant $\mathfrak c_1=\frac52$ of Theorem 2.1).
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Theorem 2.1 (8), (10) with a = 1 (p. 7–8), and Theorem 2.2 (14), p. 10

import Mathlib
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1

theorem cost_le_a1 (R : ℕ) (hR : 1 ≤ R) (γ₀ K : ℝ) (hγ₀ : 0 < γ₀) (hK : 0 ≤ K) :
    cost R γ₀ (fun r => K * (R : ℝ) ^ 2 * (2 : ℝ) ^ (-(r : ℝ)))
      ≤ 5 / 2 * K / γ₀ * (R : ℝ) ^ 3 := by sorry

end MLLangevin.ConvexA1
