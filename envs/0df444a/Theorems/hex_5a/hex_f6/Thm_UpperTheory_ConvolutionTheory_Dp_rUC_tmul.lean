-- Prove2me | Theorems.hex_5a.hex_f6.Thm_UpperTheory_ConvolutionTheory_Dp_rUC_tmul
-- name    : UpperTheory.ConvolutionTheory.Dp.rUC_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:04:41.42907+00:00
-- url     : https://prove2.me/theorems/5af6784b-4c5a-5787-9256-4c7aabbba0bb
-- title:
--   Dp: r UC tmul
-- statement:
--   The Dp construction uses the r UC tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactCenGen.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactCenGen.lean#L20-L25

import Definitions.hex_6d.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CentralIntegrated
import Definitions.hex_42.hex_46.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactSpec
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactCenGen
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
open scoped TensorProduct
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Dp

theorem UpperTheory.ConvolutionTheory.Dp.rUC_tmul {K : Type} [Field K] [NumberField K] {n : ℕ} (c : ℂ) (p : UEnv K n) (f : (isExpLieAlgebra K n).smoothFuns (F := ℂ))
    (g : archGroup K n) : (rUC (c ⊗ₜ p) f).1 g = c * ((isExpLieAlgebra K n).rightUAction p f).1 g := by sorry
