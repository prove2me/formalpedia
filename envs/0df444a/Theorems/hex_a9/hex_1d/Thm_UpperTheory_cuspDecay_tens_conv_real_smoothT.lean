-- Prove2me | Theorems.hex_a9.hex_1d.Thm_UpperTheory_cuspDecay_tens_conv_real_smoothT
-- name    : UpperTheory.cuspDecay_tens_conv_real_smoothT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:54:05.845838+00:00
-- url     : https://prove2.me/theorems/a91db1bf-1c90-5bfb-91d9-5f3e745f81d6
-- title:
--   Upper Theory: cusp Decay tens conv real smooth T
-- statement:
--   The Upper Theory construction uses the cusp Decay tens conv real smooth T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CuspDecayTensConvRealSmoothT.lean#L16-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CuspDecayTensConvRealSmoothT.lean#L16-L49

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayArchConvFinAvg
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsContDiffArchMatrixExtensionOfSmooth
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_TensConvEqArchConv
import Definitions.hex_a5.hex_f1.Def_Development_AutomorphicArithmetic_TwistedTraces_FinAvgTensOfLeftInvariant
import Definitions.hex_2b.hex_bf.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayTensConvRealSmoothT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ContDiff

theorem UpperTheory.cuspDecay_tens_conv_real_smoothT :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (G1 K n)) [μ.IsHaarMeasure]
        (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (κ γ : TI K n) (e : TF K n)
        (U : Subgroup (AdelicGLn.integralFiniteGL K n)), IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)) →
        SmoothT κ → (∀ g, (κ g).im = 0) →
        (∀ u ∈ U, ∀ h, e ((u : AdelicGLn.FiniteAdelicGL K n) * h) = e h) → CuspDecay μ (tens (conv ν κ γ) e) := by sorry
