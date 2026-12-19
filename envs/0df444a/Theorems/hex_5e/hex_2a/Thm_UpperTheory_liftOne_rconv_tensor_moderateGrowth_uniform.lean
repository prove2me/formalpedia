-- Prove2me | Theorems.hex_5e.hex_2a.Thm_UpperTheory_liftOne_rconv_tensor_moderateGrowth_uniform
-- name    : UpperTheory.liftOne_rconv_tensor_moderateGrowth_uniform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:51:13.28134+00:00
-- url     : https://prove2.me/theorems/5e2adfda-b15c-55e7-9172-622a76e6c2b8
-- title:
--   Upper Theory: lift One rconv tensor moderate Growth uniform
-- statement:
--   The Upper Theory construction uses the lift One rconv tensor moderate Growth uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LiftOneRconvTensorModerateGrowthUniform.lean#L59-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LiftOneRconvTensorModerateGrowthUniform.lean#L59-L130

import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
import Definitions.hex_85.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HtProj
import Definitions.hex_82.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HtCompact
import Definitions.hex_d4.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_PolyBdAll
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_9f.hex_aa.Def_Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvTensorModerateGrowthUniform
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C

theorem UpperTheory.liftOne_rconv_tensor_moderateGrowth_uniform :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], Compat μ ν m →
          ∀ (β : TI K n) (e : TF K n), SmoothT β → ∃ N : ℕ, ∀ u : UC K n, ∃ B : ℝ, ∀ (φ : LL μ) (g : AdelicGLn.AdelicGL K n),
            ‖liftOne (rconv (rationalGLOne K n) μ (tens (lact u β) e) φ) g‖ ≤ B * ‖φ‖ * AutomorphicForm.height g ^ N := by sorry
