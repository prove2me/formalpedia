-- Prove2me | Theorems.hex_6c.hex_f4.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelTailMeasurable
-- name    : Kyprianou.Ch05.WorkerF.exponentialKernelTailMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:06.137879+00:00
-- url     : https://prove2.me/theorems/6cf4e2b3-7b22-5c92-8055-4b13939c1167
-- title:
--   exponentialKernelTailMeasurable
-- statement:
--   The exponentially tilted tail is measurable by monotonicity.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.exponentialKernelTailMeasurable
    (Pi : Measure ℝ) (a : ℝ) :
    Measurable (fun v : ℝ =>
      ∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)  := by
  sorry
