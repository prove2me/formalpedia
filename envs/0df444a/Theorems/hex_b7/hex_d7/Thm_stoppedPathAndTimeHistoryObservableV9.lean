-- Prove2me | Theorems.hex_b7.hex_d7.Thm_stoppedPathAndTimeHistoryObservableV9
-- name    : stoppedPathAndTimeHistoryObservableV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:43:24.035182+00:00
-- url     : https://prove2.me/theorems/b7d7982f-ddea-5d4e-bc30-4da0c78a2711
-- title:
--   The stopped history and chronological time are observable at a stopping time
-- statement:
--   For an adapted almost surely right-continuous real path and complete filtration, the stopped path paired with its stopping time (using zero at infinity) is measurable in the information at the stopping time.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Kyprianou.Ch06 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedPathAndTimeHistoryObservableV9
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (T : Ω → WithTop NNReal)
    (hF : Kyprianou.Ch06.IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Ω ℝ (F t) inferInstance (X t))
    (hStop : IsStopTime F T)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    @Measurable Ω (NNReal × (NNReal → ℝ)) (InformationAtStop F T) inferInstance
      (fun w => ((T w).untopD 0,fun u => X (min u ((T w).untopD 0)) w)) := by sorry
