-- Prove2me | Theorems.hex_ca.hex_6a.Thm_UpperTheory_ConvolutionTheory_Tf_rconvSlice
-- name    : UpperTheory.ConvolutionTheory.Tf.rconvSlice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:46:52.794402+00:00
-- url     : https://prove2.me/theorems/ca6a750a-e63b-5980-9855-c4d1ecafef5f
-- title:
--   Tf: rconv Slice
-- statement:
--   The Tf construction uses the rconv Slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/RconvSlice.lean#L142-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/RconvSlice.lean#L142-L198

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_40.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RrTens
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_30.hex_56.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_SliceAct
import Definitions.hex_c1.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactConv
import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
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

theorem UpperTheory.ConvolutionTheory.Tf.rconvSlice :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], Compat μ ν m →
      ∀ (β₁ β₂ : TI K n) (e : TF K n) (φ : LL μ), SmoothT β₁ →
      (∀ x, rconv (rationalGLOne K n) μ (tens (conv ν β₁ β₂) e) φ x =
        ∫ a, β₁ a * rconv (rationalGLOne K n) μ (tens β₂ e) φ (x * archP K n a) ∂ν) ∧
      ∃ h : liftOne (rconv (rationalGLOne K n) μ (tens (conv ν β₁ β₂) e) φ) ∈ archSmooth K n, ∀ u : UC K n,
        (uAct u ⟨_, h⟩ : AdelicGLn.AdelicGL K n → ℂ) =
          liftOne (rconv (rationalGLOne K n) μ (tens (conv ν (lact u β₁) β₂) e) φ) := by sorry
