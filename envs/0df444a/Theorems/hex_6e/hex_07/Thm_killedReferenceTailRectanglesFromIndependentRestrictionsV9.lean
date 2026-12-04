-- Prove2me | Theorems.hex_6e.hex_07.Thm_killedReferenceTailRectanglesFromIndependentRestrictionsV9
-- name    : killedReferenceTailRectanglesFromIndependentRestrictionsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:05:13.734036+00:00
-- url     : https://prove2.me/theorems/6e07c0ac-95e2-5536-9cee-ac312e7908c7
-- title:
--   Stopped reference rectangles factor before killing
-- statement:
--   Prefix counts on surviving paths factor from the lifetime and terminal mark.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem killedReferenceTailRectanglesFromIndependentRestrictionsV9
    {Ω E J : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace J]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nf Nk : Ω → Measure (NNReal × E))
    (hf : Measurable Nf) (hk : Measurable Nk)
    (hInd : Measure.map (fun w => (Nf w,Nk w)) P =
      (Measure.map Nf P).prod (Measure.map Nk P))
    (L : Ω → WithTop NNReal) (mark : Ω → J)
    (config : Ω → Measure (NNReal × E))
    (hPrior : ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < L w →
      (config w).restrict {a | a.1 ≤ s} = (Nf w).restrict {a | a.1 ≤ s})
    (hTrace : ∀ (t : NNReal) (C : Set J), MeasurableSet C →
      ∃ B : Set (Measure (NNReal × E)), MeasurableSet B ∧
        ∀ᵐ w ∂P, Nk w ∈ B ↔ ((t : WithTop NNReal) < L w ∧ mark w ∈ C))
    (s t : NNReal) (hst : s ≤ t)
    (A : Set (Measure (NNReal × E))) (hA : MeasurableSet A)
    (C : Set J) (hC : MeasurableSet C) :
    P {w | (t : WithTop NNReal) < L w ∧
      (config w).restrict {a | a.1 ≤ s} ∈ A ∧ mark w ∈ C} =
      P {w | (Nf w).restrict {a | a.1 ≤ s} ∈ A} *
      P {w | (t : WithTop NNReal) < L w ∧ mark w ∈ C} := by sorry
