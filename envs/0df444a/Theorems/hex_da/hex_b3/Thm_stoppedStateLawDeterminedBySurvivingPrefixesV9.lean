-- Prove2me | Theorems.hex_da.hex_b3.Thm_stoppedStateLawDeterminedBySurvivingPrefixesV9
-- name    : stoppedStateLawDeterminedBySurvivingPrefixesV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:19:52.794296+00:00
-- url     : https://prove2.me/theorems/dab3141e-4257-5cf2-87c7-fe44040befad
-- title:
--   Surviving prefixes determine the full stopped state
-- statement:
--   Joint laws of lifetime, observed mark and each fixed prefix on survival determine the law of the full stopped state.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_38.hex_11.Thm_jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
import Theorems.hex_74.hex_5a.Thm_measurableFiniteCutoffsExhaustLifetimeV9
import Theorems.hex_ac.hex_a9.Thm_jointPrefixLawSelectedByFiniteClockChoiceV9
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedStateLawDeterminedBySurvivingPrefixesV9
    {Ω Ω' E Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (L : Ω → WithTop NNReal) (L' : Ω' → WithTop NNReal)
    (X : Ω → Z) (X' : Ω' → Z)
    (N : Ω → Measure (NNReal × E)) (N' : Ω' → Measure (NNReal × E))
    (hL : Measurable L) (hL' : Measurable L') (hX : Measurable X) (hX' : Measurable X')
    (hN : Measurable N) (hN' : Measurable N')
    (hPpos : ∀ᵐ w ∂P, 0 < L w) (hQpos : ∀ᵐ w ∂Q, 0 < L' w)
    (hPSupport : ∀ᵐ w ∂P, (N w).restrict {a | (a.1 : WithTop NNReal) < L w} = N w)
    (hQSupport : ∀ᵐ w ∂Q, (N' w).restrict {a | (a.1 : WithTop NNReal) < L' w} = N' w)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hPrefix : ∀ s : NNReal,
      Measure.map (fun w => ((L w,X w),(N w).restrict {a | a.1 ≤ s}))
        (P.restrict {w | (s : WithTop NNReal) < L w}) =
      Measure.map (fun w => ((L' w,X' w),(N' w).restrict {a | a.1 ≤ s}))
        (Q.restrict {w | (s : WithTop NNReal) < L' w})) :
    Measure.map (fun w => ((L w,X w),N w)) P =
      Measure.map (fun w => ((L' w,X' w),N' w)) Q := by sorry
