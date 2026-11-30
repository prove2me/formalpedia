-- Prove2me | Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
-- name    : Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:18:36.785303+00:00
-- url     : https://prove2.me/theorems/c681f07c-c19f-530f-abcf-950d279f1ca5
-- title:
--   Lemma 6.9 (corrected): inverse local time and its left limit are stopping times
-- statement:
--   Under the original admissibility hypotheses for the local time at the maximum, additionally assume every ambient probability-null set is measurable in every filtration sigma-algebra. Then both the strict inverse local time and its left limit are stopping times at every nonnegative level. This corrects the disproved original a8aa4984-be4b-4ec6-8184-52fd26acda98 without weakening any conclusion.
-- source:
--   Kyprianou (2006), first edition, Lemma 6.9, p. 148; explicit usual filtration completeness required by the accepted disproof of the original formalisation.

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) :
    ∀ s : NNReal,
      IsStopTime F (fun w => inverseLocalTime L s w) ∧
      IsStopTime F (fun w => inverseLocalTimeLeft L s w) := by sorry
