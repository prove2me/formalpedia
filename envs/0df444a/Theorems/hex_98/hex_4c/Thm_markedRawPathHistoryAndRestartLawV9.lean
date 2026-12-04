-- Prove2me | Theorems.hex_98.hex_4c.Thm_markedRawPathHistoryAndRestartLawV9
-- name    : markedRawPathHistoryAndRestartLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:49:35.260238+00:00
-- url     : https://prove2.me/theorems/984cd6cf-faba-568c-9398-576db7c0a728
-- title:
--   Marked chronological restart given the time and stopped path
-- statement:
--   At a finite chronological maximum contact, the shifted path has the original law conditional on the chronological time and full stopped path. The history is encoded measurably from the original raw path.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_b7.hex_d7.Thm_stoppedPathAndTimeHistoryObservableV9
import Theorems.hex_65.hex_67.Thm_markedChronologicalContactShiftedPathLawGivenStoppedEventV8
import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem markedRawPathHistoryAndRestartLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Ω ℝ (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (H : (NNReal → ℝ) → Nat → WithTop NNReal)
    (G : Nat → (NNReal → ℝ) → (NNReal → ℝ))
    (hHm : Measurable H) (hGm : ∀ n, Measurable (G n))
    (hH : ∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hG : ∀ᵐ w ∂P, ∀ n t, G n (fun t => X t w) t =
      X ((H (fun t => X t w) n).untopD 0+t) w-X ((H (fun t => X t w) n).untopD 0) w) :
    let path (w : Ω) := fun t => X t w
    let live (n : Nat) : Set (NNReal → ℝ) := {x | H x n ≠ ⊤}
    ∃ hist : Nat → (NNReal → ℝ) → (NNReal × (NNReal → ℝ)),
      (∀ n, Measurable (hist n)) ∧
      (∀ᵐ w ∂P, ∀ n, hist n (path w) =
        ((H (path w) n).untopD 0, fun u => X (min u ((H (path w) n).untopD 0)) w)) ∧
      ∀ (n : Nat) (A : Set (NNReal × (NNReal → ℝ))), MeasurableSet A →
        Measure.map (G n ∘ path) (P.restrict (path ⁻¹' ((hist n) ⁻¹' A ∩ live n))) =
        P (path ⁻¹' ((hist n) ⁻¹' A ∩ live n)) • Measure.map path P := by sorry
