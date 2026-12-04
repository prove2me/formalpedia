-- Prove2me | Theorems.hex_c5.hex_99.Thm_jointSurvivingPrefixLawFromTailRectanglesV9
-- name    : jointSurvivingPrefixLawFromTailRectanglesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:49:17.936151+00:00
-- url     : https://prove2.me/theorems/c5990ab8-d0f0-5ddf-bcf0-b88ddea0669f
-- title:
--   Tail rectangles determine the joint law of a surviving prefix
-- statement:
--   Joint tail probabilities of lifetime, terminal mark tests and prefix-configuration tests at all higher cuts determine the full joint law of lifetime, terminal mark and prefix restricted to survival.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem jointSurvivingPrefixLawFromTailRectanglesV9
    {Ω Ω' Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z) (N : Ω → Measure E) (N' : Ω' → Measure E)
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N') (s : NNReal)
    (hEq : ∀ t : NNReal, s ≤ t → ∀ A : Set Z, MeasurableSet A →
      ∀ B : Set (Measure E), MeasurableSet B →
      P {w | (t : WithTop NNReal) < L w ∧ X w ∈ A ∧ N w ∈ B} =
      Q {w | (t : WithTop NNReal) < L' w ∧ X' w ∈ A ∧ N' w ∈ B}) :
    Measure.map (fun w => ((L w,X w),N w)) (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),N' w)) (Q.restrict {w | (s : WithTop NNReal) < L' w}) := by sorry
