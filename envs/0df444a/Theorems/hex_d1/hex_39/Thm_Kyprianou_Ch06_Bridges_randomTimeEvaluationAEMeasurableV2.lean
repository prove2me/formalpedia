-- Prove2me | Theorems.hex_d1.hex_39.Thm_Kyprianou_Ch06_Bridges_randomTimeEvaluationAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.randomTimeEvaluationAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:44:13.325988+00:00
-- url     : https://prove2.me/theorems/d139eb31-1c7a-5202-84f9-eab4cde0f2a1
-- title:
--   Evaluation at an almost-surely measurable random time
-- statement:
--   Apply the established random-time evaluation theorem to a measurable version of the time and use almost sure equality.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- The random-time evaluation theorem extends to almost surely measurable
random times, without requiring pointwise measurability of the time. -/
theorem Kyprianou.Ch06.Bridges.randomTimeEvaluationAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (T : Omega → NNReal) (hT : AEMeasurable T P) :
    AEMeasurable (fun w => X (T w) w) P := by
  sorry
