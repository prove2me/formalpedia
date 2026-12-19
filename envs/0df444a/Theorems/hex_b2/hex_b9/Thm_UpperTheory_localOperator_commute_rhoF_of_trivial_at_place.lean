-- Prove2me | Theorems.hex_b2.hex_b9.Thm_UpperTheory_localOperator_commute_rhoF_of_trivial_at_place
-- name    : UpperTheory.localOperator_commute_rhoF_of_trivial_at_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:03:35.092332+00:00
-- url     : https://prove2.me/theorems/b2b93076-a447-5a40-9951-fae0836fae34
-- title:
--   Upper Theory: local Operator commute rho F of trivial at place
-- statement:
--   The Upper Theory construction uses the local Operator commute rho F of trivial at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalTestFunctions/LocalOperatorCommuteRhoFOfTrivialAtPlace.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalTestFunctions/LocalOperatorCommuteRhoFOfTrivialAtPlace.lean#L15-L35

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_bd.hex_fe.Def_Development_AutomorphicArithmetic_LocalTestFunctions_LocalOperatorCommuteRhoFOfTrivialAtPlace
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

theorem UpperTheory.localOperator_commute_rhoF_of_trivial_at_place :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
          [MeasurableSpace (Gw n w)] (mw : Measure (Gw n w)) (φ : Gw n w → ℂ) (T : LL μ →L[ℂ] LL μ), IsOloc μ w mw φ T →
          ∀ h : AdelicGLn.FiniteAdelicGL K n, finAt w (finEmb K n h) = 1 → Commute T (rhoF μ h) := by sorry
