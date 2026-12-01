-- Prove2me | Theorems.hex_64.hex_22.Thm_Kyprianou_Ch06_Bridges_excursionInverseClockIsStopTimeV2
-- name    : Kyprianou.Ch06.Bridges.excursionInverseClockIsStopTimeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:29:02.798471+00:00
-- url     : https://prove2.me/theorems/6422c375-d528-5fe4-a5b9-83ee5021523b
-- title:
--   Excursion inverse clock is a stopping time
-- statement:
--   The canonical excursion inverse clock at level s is a stopping time. Restates the proved inverse-local-time stopping property for the V2 clock. Small piece for Theorem 6.15 part 1 strict-tail regeneration.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Uses proved inverseLocalTimeStoppingTimesComplete.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.excursionInverseClockIsStopTimeV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (s : NNReal) :
    IsStopTime F (excursionInverseClockV2 L s) := by sorry
