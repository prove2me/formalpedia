-- Prove2me | Theorems.hex_55.hex_b7.Thm_Kyprianou_Ch05_positiveStripShrinkingLeftLimitV1WeightedV1
-- name    : Kyprianou.Ch05.positiveStripShrinkingLeftLimitV1WeightedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:23:52.065462+00:00
-- url     : https://prove2.me/theorems/55b78542-912b-584d-9851-4c63943f4e7e
-- title:
--   positiveStripShrinkingLeftLimitV1WeightedV1
-- statement:
--   Weighted or generic mark-space extension of the verified scalar Poisson jump construction.
-- source:
--   Kyprianou (2006), Exercise 5.4, common Poisson measure and time fibres.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Complex Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveStripShrinkingLeftLimitV1WeightedV1
    {E : Type} [MeasurableSpace E] (q : E → ℝ) (hq : Measurable q)
    (mu : Measure (ℝ × E)) (t : NNReal) (ht : 0 < t)
    (hf : (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂mu) < ⊤) :
    Tendsto (fun s : NNReal => (∫⁻ z in Ioc (s : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂mu).toReal) (nhdsWithin t (Iio t))
      (nhds ((∫⁻ z in {(t : ℝ)} ×ˢ ({y : E | 0 < q y}), ENNReal.ofReal (q z.2) ∂mu).toReal)) := by sorry
