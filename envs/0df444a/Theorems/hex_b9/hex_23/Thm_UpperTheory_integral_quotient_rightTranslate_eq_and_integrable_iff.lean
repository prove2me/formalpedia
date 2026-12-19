-- Prove2me | Theorems.hex_b9.hex_23.Thm_UpperTheory_integral_quotient_rightTranslate_eq_and_integrable_iff
-- name    : UpperTheory.integral_quotient_rightTranslate_eq_and_integrable_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:52:54.850395+00:00
-- url     : https://prove2.me/theorems/b9230de9-efb8-51ff-8ad5-2d9ddbec56d6
-- title:
--   Upper Theory: integral quotient right Translate eq and integrable iff
-- statement:
--   The Upper Theory construction uses the integral quotient right Translate eq and integrable iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegralQuotientRightTranslateEqAndIntegrableIff.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegralQuotientRightTranslateEqAndIntegrableIff.lean#L6-L25

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_81.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralQuotientRightTranslateEqAndIntegrableIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.integral_quotient_rightTranslate_eq_and_integrable_iff :
    ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (h : GA E r → ℂ), AutomorphicForm.IsLeftInvariant h → ∀ g ∈ normOneGL E r,
      (∫ y : RightCosetSpace (rationalGLOne E r), h (((Quotient.out y : normOneGL E r) : GA E r) * g) ∂(quotientMeasure (rationalGLOne E r) (mu1 E r)) = ∫ y : RightCosetSpace (rationalGLOne E r), h ((Quotient.out y : normOneGL E r) : GA E r) ∂(quotientMeasure (rationalGLOne E r) (mu1 E r))) ∧
      (Integrable (fun y : RightCosetSpace (rationalGLOne E r) => h (((Quotient.out y : normOneGL E r) : GA E r) * g)) (quotientMeasure (rationalGLOne E r) (mu1 E r)) ↔ Integrable (fun y : RightCosetSpace (rationalGLOne E r) => h ((Quotient.out y : normOneGL E r) : GA E r)) (quotientMeasure (rationalGLOne E r) (mu1 E r))) := by sorry
