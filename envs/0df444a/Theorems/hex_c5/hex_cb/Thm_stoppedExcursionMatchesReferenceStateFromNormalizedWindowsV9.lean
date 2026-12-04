-- Prove2me | Theorems.hex_c5.hex_cb.Thm_stoppedExcursionMatchesReferenceStateFromNormalizedWindowsV9
-- name    : stoppedExcursionMatchesReferenceStateFromNormalizedWindowsV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:27:06.892913+00:00
-- url     : https://prove2.me/theorems/c5cb688b-7b6a-5836-963f-653121ea7ad0
-- title:
--   Normalized windows and terminal races determine the stopped excursion law
-- statement:
--   The normalized surviving-prefix law and the terminal-race rectangles identify the joint lifetime, terminal mark and stopped configuration law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_38.hex_11.Thm_jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
import Theorems.hex_74.hex_5a.Thm_measurableFiniteCutoffsExhaustLifetimeV9
import Theorems.hex_ac.hex_a9.Thm_jointPrefixLawSelectedByFiniteClockChoiceV9
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Algebra.Order.Archimedean.Basic
import Theorems.hex_c5.hex_99.Thm_jointSurvivingPrefixLawFromTailRectanglesV9
import Theorems.hex_a1.hex_e0.Thm_stoppedExcursionLifetimeTerminalAndPriorRectangleV9
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionMatchesReferenceStateFromNormalizedWindowsV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure W) [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hSupport : ∀ᵐ w ∂P, (config w).restrict {a | (a.1 : WithTop NNReal) < life w} = config w)
    (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (C Nf : W → Measure (NNReal × ExcursionMarkV2))
    (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C) (hNf : Measurable Nf)
    (hLpos : ∀ᵐ w ∂P', 0 < L w)
    (hSupport' : ∀ᵐ w ∂P', (C w).restrict {a | (a.1 : WithTop NNReal) < L w} = C w) :
    let Q (s : NNReal) := (P {w | (s : WithTop NNReal) < life w})⁻¹ •
      P.restrict {w | (s : WithTop NNReal) < life w}
    let R (s : NNReal) : Set (NNReal × ExcursionMarkV2) := {a | a.1 ≤ s}
    (∀ s : NNReal, Measure.map (fun w => (config w).restrict (R s)) (Q s) =
      Measure.map (fun w => (Nf w).restrict (R s)) P') →
    (∀ s t : NNReal, s ≤ t → ∀ A : Set (Measure (NNReal × ExcursionMarkV2)), MeasurableSet A →
      ∀ B : Set (Option ExcursionMarkV2), MeasurableSet B →
      P' {w | (t : WithTop NNReal) < L w ∧ (C w).restrict (R s) ∈ A ∧ J w ∈ B} =
        P' {w | (Nf w).restrict (R s) ∈ A} * ENNReal.ofReal (Real.exp (-q * (t:ℝ))) *
          P {w | term w ∈ B}) →
    Measure.map (fun w => (life w,term w,config w)) P =
      Measure.map (fun w => (L w,J w,C w)) P' := by sorry
