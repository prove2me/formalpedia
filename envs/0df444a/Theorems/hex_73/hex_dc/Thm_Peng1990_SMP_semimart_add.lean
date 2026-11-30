-- Prove2me | Theorems.hex_73.hex_dc.Thm_Peng1990_SMP_semimart_add
-- name    : Peng1990.SMP.semimart_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:41.855083+00:00
-- url     : https://prove2.me/theorems/73dc6d8d-c739-59c1-9de7-1c8cbb049551
-- title:
--   Linear combinations of Itô semimartingales
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). If $X$ and $Y$ are Itô semimartingales with data $(X_0,a,\gamma)$ and $(Y_0,b,\delta)$ and $c\in\mathbb R$, then $X+cY$ is an Itô semimartingale with data $(X_0+cY_0,\ a+cb,\ \gamma+c\delta)$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. linearity of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_add {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ}
  {γ δ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ)
  (hY : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B Y Y0 b δ) (c : ℝ) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => X t ω + c * Y t ω)
      (fun ω => X0 ω + c * Y0 ω) (fun s ω => a s ω + c * b s ω)
      (fun j s ω => γ j s ω + c * δ j s ω) := by sorry
