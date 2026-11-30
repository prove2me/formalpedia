-- Prove2me | Theorems.hex_a7.hex_3c.Thm_Kyprianou_Ch05_WorkerF_compactificationMoments
-- name    : Kyprianou.Ch05.WorkerF.compactificationMoments
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:39.138625+00:00
-- url     : https://prove2.me/theorems/a73ceeab-58e7-4188-a279-f4ffb7b360a0
-- title:
--   compactificationMoments
-- statement:
--   Exponential compactification converts Laplace transforms to moments.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.compactificationMoments
    (μ : Measure ℝ) (n : ℕ) :
    (∫⁻ y, ENNReal.ofReal (y ^ n) ∂Measure.map (fun v : ℝ => Real.exp (-v)) μ) =
    (∫⁻ v, ENNReal.ofReal (Real.exp (-(n : ℝ)*v)) ∂μ)  := by
  sorry
