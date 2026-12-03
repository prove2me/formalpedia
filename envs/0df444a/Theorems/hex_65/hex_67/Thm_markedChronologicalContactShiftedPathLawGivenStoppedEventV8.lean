-- Prove2me | Theorems.hex_65.hex_67.Thm_markedChronologicalContactShiftedPathLawGivenStoppedEventV8
-- name    : markedChronologicalContactShiftedPathLawGivenStoppedEventV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:29:19.805873+00:00
-- url     : https://prove2.me/theorems/6567ac23-a677-5769-87b8-814605911db4
-- title:
--   Shifted path law at a chronological maximum contact given stopped past
-- statement:
--   At the nth finite chronological maximum contact of an independently marked maximum clock, the shifted Lévy path has the original law jointly with any event measurable at that chronological stopping time.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem markedChronologicalContactShiftedPathLawGivenStoppedEventV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C (w : Ω) : Set NNReal := {r | X r w = runningMaximum X r w}
    let T (n : Nat) (w : Ω) : WithTop NNReal :=
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    ∀ (n : Nat) (B : Set Ω), @MeasurableSet Ω (InformationAtStop F (T n)) B →
      ∀ (A : Set (NNReal → ℝ)), MeasurableSet A →
      P {w | T n w ≠ ⊤ ∧ w ∈ B ∧ (fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w) ∈ A} =
      P {w | T n w ≠ ⊤ ∧ w ∈ B} * P {w | (fun t => X t w) ∈ A} := by sorry
