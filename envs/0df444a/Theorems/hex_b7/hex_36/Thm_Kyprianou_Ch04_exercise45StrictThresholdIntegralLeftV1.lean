-- Prove2me | Theorems.hex_b7.hex_36.Thm_Kyprianou_Ch04_exercise45StrictThresholdIntegralLeftV1
-- name    : Kyprianou.Ch04.exercise45StrictThresholdIntegralLeftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:29:01.89958+00:00
-- url     : https://prove2.me/theorems/b7363e77-9ceb-4749-abaf-c0c020f8ecd5
-- title:
--   Strict threshold integrals converge from below to closed threshold integrals
-- statement:
--   Strict threshold integrals converge from below to closed threshold integrals
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- As strict thresholds approach from below, the limiting integral retains the boundary. -/
theorem Kyprianou.Ch04.exercise45StrictThresholdIntegralLeftV1 {E : Type} [MeasurableSpace E] (μ : Measure E)
    (x g : E → ℝ) (hx : Measurable x) (hg : Integrable g μ) (a : ℝ) :
    Tendsto (fun r : ℝ => ∫ z in {z | r < x z}, g z ∂μ)
      (nhdsWithin a (Iio a)) (nhds (∫ z in {z | a ≤ x z}, g z ∂μ)) := by
  sorry
