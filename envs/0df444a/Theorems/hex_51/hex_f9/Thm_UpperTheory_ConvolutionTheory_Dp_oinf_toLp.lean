-- Prove2me | Theorems.hex_51.hex_f9.Thm_UpperTheory_ConvolutionTheory_Dp_oinf_toLp
-- name    : UpperTheory.ConvolutionTheory.Dp.oinf_toLp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:06:51.81998+00:00
-- url     : https://prove2.me/theorems/51f9dbf5-3374-521d-9fe7-87f3d4686bd7
-- title:
--   Dp: oinf to Lp
-- statement:
--   The Dp construction uses the oinf to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactCenGen.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactCenGen.lean#L13-L18

import Definitions.hex_6d.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CentralIntegrated
import Definitions.hex_42.hex_46.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactSpec
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactCenGen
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

theorem UpperTheory.ConvolutionTheory.Dp.oinf_toLp {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : TI K n) (w : CuspL2 μ) :
    Oinf μ ν β (toLp μ w) = toLp μ ((archRepT μ).integrated ν β w) := by sorry
