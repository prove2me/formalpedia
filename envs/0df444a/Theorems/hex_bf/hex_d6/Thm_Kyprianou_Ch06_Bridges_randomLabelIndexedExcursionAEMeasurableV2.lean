-- Prove2me | Theorems.hex_bf.hex_d6.Thm_Kyprianou_Ch06_Bridges_randomLabelIndexedExcursionAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.randomLabelIndexedExcursionAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:21:29.080285+00:00
-- url     : https://prove2.me/theorems/bfd651bc-1b9a-5ab8-908a-dee557e2a079
-- title:
--   Measurability of the indexed excursion at a random clock label
-- statement:
--   Measurable random inverse labels yield measurable lifetime, stopped path, countable dense depth, and terminal height. Almost sure validity allows the trace-measurable optional lift.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Random measurable clock labels determine measurable optional marks. -/
theorem Kyprianou.Ch06.Bridges.randomLabelIndexedExcursionAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hv : ∀ᵐ w ∂P, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L (s w) w = some z → ValidExcursionMarkV2 z) :
    AEMeasurable (fun w => indexedExcursionV2 X L (s w) w) P := by
  sorry
