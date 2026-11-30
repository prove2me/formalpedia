-- Prove2me | Theorems.hex_81.hex_5d.Thm_Kyprianou_Ch04_strictThresholdIntegralRightV1
-- name    : Kyprianou.Ch04.strictThresholdIntegralRightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:11:18.814438+00:00
-- url     : https://prove2.me/theorems/815d8a3a-9952-4b5d-88b8-795053b7be0b
-- title:
--   strictThresholdIntegralRightV1
-- statement:
--   Strict upper threshold integrals of an integrable function are right continuous by dominated convergence.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.strictThresholdIntegralRightV1 {E : Type} [MeasurableSpace E] (μ : Measure E)
    (x g : E → ℝ) (hx : Measurable x) (hg : Integrable g μ) (a : ℝ) :
    ContinuousWithinAt (fun r : ℝ => ∫ z in {z | r < x z}, g z ∂μ) (Ici a) a := by
  sorry
