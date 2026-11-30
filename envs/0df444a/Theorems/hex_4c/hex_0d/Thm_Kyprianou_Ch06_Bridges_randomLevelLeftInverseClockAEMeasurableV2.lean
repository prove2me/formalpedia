-- Prove2me | Theorems.hex_4c.hex_0d.Thm_Kyprianou_Ch06_Bridges_randomLevelLeftInverseClockAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.randomLevelLeftInverseClockAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:45:38.09676+00:00
-- url     : https://prove2.me/theorems/4c0dcd6a-7502-5677-8874-a17ab2ca1e7c
-- title:
--   Measurable left inverse at a random local-time label
-- statement:
--   The left inverse at an almost-surely measurable random local-time label is almost-surely measurable under the same monotone clock assumptions.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The left inverse evaluated at a random local-time label is also almost
surely measurable. Dense labels suffice because the strict inverse is monotone
in its label on every path. -/
theorem Kyprianou.Ch06.Bridges.randomLevelLeftInverseClockAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (fun w => excursionInverseClockLeftV2 L (s w) w) P := by
  sorry
