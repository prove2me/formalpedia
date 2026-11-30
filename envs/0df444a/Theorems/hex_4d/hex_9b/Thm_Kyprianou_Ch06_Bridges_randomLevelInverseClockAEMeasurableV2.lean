-- Prove2me | Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.randomLevelInverseClockAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:44:07.398394+00:00
-- url     : https://prove2.me/theorems/4d9b09e0-aebb-5448-94b8-9fb613263d0c
-- title:
--   Measurable strict inverse at a random local-time label
-- statement:
--   The strict inverse evaluated at an almost surely measurable random local-time level is almost surely measurable for a coordinate-measurable almost surely monotone clock.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The strict inverse at a measurable random clock level is almost surely
measurable for a coordinate-measurable almost surely increasing clock. -/
theorem Kyprianou.Ch06.Bridges.randomLevelInverseClockAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (fun w => excursionInverseClockV2 L (s w) w) P := by
  sorry
