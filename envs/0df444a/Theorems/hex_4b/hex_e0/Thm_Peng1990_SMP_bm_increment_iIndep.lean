-- Prove2me | Theorems.hex_4b.hex_e0.Thm_Peng1990_SMP_bm_increment_iIndep
-- name    : Peng1990.SMP.bm_increment_iIndep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:44.876045+00:00
-- url     : https://prove2.me/theorems/4be04c88-0886-556d-a8f2-ee2962f91164
-- title:
--   The coordinates of a Brownian increment are independent
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. For $0\le s\le t$ the real random variables $B^1(t)-B^1(s),\dots,B^d(t)-B^d(s)$ are mutually independent.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 967 (setting)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.bm_increment_iIndep {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (j : Fin d) (ω : Ω) => B t ω j - B s ω j) P := by sorry
