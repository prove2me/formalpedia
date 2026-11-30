-- Prove2me | Theorems.hex_d9.hex_51.Thm_Peng1990_SMP_semimart_expect_mul
-- name    : Peng1990.SMP.semimart_expect_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:26.589707+00:00
-- url     : https://prove2.me/theorems/d951828a-13d3-57c4-bbdf-4129fabd172a
-- title:
--   Itô product rule in expectation
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). For Itô semimartingales $X,Y$ with data $(X_0,a,\gamma)$, $(Y_0,b,\delta)$ and $t\le T$,
--   $$E[X(t)Y(t)]=E[X_0Y_0]+E\int_0^t\Big(X(s)b(s)+a(s)Y(s)+\sum_{j=1}^d\gamma_j(s)\delta_j(s)\Big)ds .$$
--   This is the duality identity behind the relation between the Riesz representers (13), (17) and the adjoint equations (19), (20).
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. duality between (12) and (19); (16) and (20)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_expect_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ}
  {γ δ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ)
  (hY : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B Y Y0 b δ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, X t ω * Y t ω ∂P = ∫ ω, X0 ω * Y0 ω ∂P +
      ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
        (X s.toNNReal ω * b s.toNNReal ω + a s.toNNReal ω * Y s.toNNReal ω
          + ∑ j, γ j s.toNNReal ω * δ j s.toNNReal ω) ∂volume ∂P := by sorry
