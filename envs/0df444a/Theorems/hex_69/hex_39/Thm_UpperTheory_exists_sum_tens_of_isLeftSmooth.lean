-- Prove2me | Theorems.hex_69.hex_39.Thm_UpperTheory_exists_sum_tens_of_isLeftSmooth
-- name    : UpperTheory.exists_sum_tens_of_isLeftSmooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:51:03.025042+00:00
-- url     : https://prove2.me/theorems/6939573b-16f1-5ae2-9b7e-453e982bd31e
-- title:
--   Upper Theory: exists sum tens of is Left Smooth
-- statement:
--   The Upper Theory construction uses the exists sum tens of is Left Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsSumTensOfIsLeftSmooth.lean#L31-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsSumTensOfIsLeftSmooth.lean#L31-L74

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_02.hex_fe.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsFiniteBasisLeftInvariantCompactSupport
import Definitions.hex_86.hex_2f.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSmoothTKbarEqRestriction
import Definitions.hex_da.hex_a9.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSumTensOfIsLeftSmooth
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

theorem UpperTheory.exists_sum_tens_of_isLeftSmooth :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ a : CC K n, IsLeftSmooth a →
        ∃ (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (_ : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
          (m : ℕ) (F : Fin m → TI K n) (e : Fin m → TF K n), (∀ j, SmoothT (F j)) ∧
          (∀ j, ∀ u ∈ U, ∀ h, e j ((u : AdelicGLn.FiniteAdelicGL K n) * h) = e j h) ∧ a = ∑ j, tens (F j) (e j) := by sorry
