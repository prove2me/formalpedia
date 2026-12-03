-- Prove2me | Theorems.hex_d5.hex_a1.Thm_markedChronologicalContactShiftedPathLawV8
-- name    : markedChronologicalContactShiftedPathLawV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:38:11.753545+00:00
-- url     : https://prove2.me/theorems/d5a1005b-0235-50f7-a652-edce817d6de0
-- title:
--   Whole shifted-path law at a fixed marked contact
-- statement:
--   At any fixed chronological maximum-contact index of the marked clock, on survival to that contact the entire shifted process path has the original law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem markedChronologicalContactShiftedPathLawV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C (w : Ω) : Set NNReal := {r | X r w = runningMaximum X r w}
    let T (n : Nat) (w : Ω) : WithTop NNReal :=
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    ∀ (n : Nat) (A : Set (NNReal → ℝ)), MeasurableSet A →
      P {w | T n w ≠ ⊤ ∧ (fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w) ∈ A} =
      P {w | T n w ≠ ⊤} * P {w | (fun t => X t w) ∈ A} := by sorry
