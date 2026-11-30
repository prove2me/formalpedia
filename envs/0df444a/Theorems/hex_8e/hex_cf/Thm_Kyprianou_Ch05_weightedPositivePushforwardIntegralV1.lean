-- Prove2me | Theorems.hex_8e.hex_cf.Thm_Kyprianou_Ch05_weightedPositivePushforwardIntegralV1
-- name    : Kyprianou.Ch05.weightedPositivePushforwardIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:47:47.252454+00:00
-- url     : https://prove2.me/theorems/8ecffa60-490b-4cb2-ab8b-c7852179fe13
-- title:
--   weightedPositivePushforwardIntegralV1
-- statement:
--   Integrals over the positive projected marks are integrals over the pushforward.
-- source:
--   Kyprianou (2006), Exercise 5.4, projected Levy measure

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedPositivePushforwardIntegralV1
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q) (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ y in Ioi (0 : ℝ), f y ∂(Pi.map q)) =
      ∫ z in {y : E | 0 < q y}, f (q z) ∂Pi := by sorry
