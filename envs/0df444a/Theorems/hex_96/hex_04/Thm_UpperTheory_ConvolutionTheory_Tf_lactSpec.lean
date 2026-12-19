-- Prove2me | Theorems.hex_96.hex_04.Thm_UpperTheory_ConvolutionTheory_Tf_lactSpec
-- name    : UpperTheory.ConvolutionTheory.Tf.lactSpec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:37:16.688776+00:00
-- url     : https://prove2.me/theorems/96040137-bbb1-539d-b1fe-040af6e0ca67
-- title:
--   Tf: lact Spec
-- statement:
--   The Tf construction uses the lact Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/LactSpec.lean#L76-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/LactSpec.lean#L76-L125

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_20.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_InvSmooth
import Definitions.hex_b3.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CenterC
import Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise

theorem UpperTheory.ConvolutionTheory.Tf.lactSpec :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (β : TI K n), SmoothT β → ∃ h : (fun g => β g⁻¹) ∈ (isExpLieAlgebra K n).smoothFuns (F := ℂ),
      (∀ (u : UC K n) (g : archGroup K n), lact u β g = (rUC u ⟨fun g => β g⁻¹, h⟩ : archGroup K n → ℂ) g⁻¹) ∧
      (∀ u, SmoothT (lact u β) ∧ tsupport (lact u β) ⊆ tsupport β) ∧ lact 1 β = β ∧
      (∀ u v, lact (u * v) β = lact u (lact v β) ∧ lact (u + v) β = lact u β + lact v β) ∧
      (∀ (c : ℂ) u, lact (c • u) β = c • lact u β ∧ lact u (c • β) = c • lact u β) ∧
      (∀ β', SmoothT β' → SmoothT (β + β') ∧ ∀ u, lact u (β + β') = lact u β + lact u β') ∧
      ∀ (a : UEnv K n) (g : archGroup K n), lact ((1 : ℂ) ⊗ₜ[ℝ] a) β g =
        ((isExpLieAlgebra K n).rightUAction a ⟨fun g => β g⁻¹, h⟩ : archGroup K n → ℂ) g⁻¹ := by sorry
