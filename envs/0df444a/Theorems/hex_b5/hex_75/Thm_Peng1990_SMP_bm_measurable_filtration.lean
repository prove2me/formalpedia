-- Prove2me | Theorems.hex_b5.hex_75.Thm_Peng1990_SMP_bm_measurable_filtration
-- name    : Peng1990.SMP.bm_measurable_filtration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:41.08205+00:00
-- url     : https://prove2.me/theorems/b575563c-3d7c-5f05-8fbd-9cdfe239eba6
-- title:
--   $B(s)$ is $\mathcal F^t$-measurable for $s\le t$
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. For $0\le s\le t$ the random vector $B(s)$ is (strongly) measurable with respect to $\mathcal F^t$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 967 (setting)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.bm_measurable_filtration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[brownianFiltration hB t] (B s) := by sorry
