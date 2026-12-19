-- Prove2me | Theorems.hex_80.hex_bb.Thm_UpperTheory_ConvolutionTheory_Dp_infZc
-- name    : UpperTheory.ConvolutionTheory.Dp.infZc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:09:21.968275+00:00
-- url     : https://prove2.me/theorems/80bbd2be-143f-5791-8cbd-e5cd456e9149
-- title:
--   Dp: inf Zc
-- statement:
--   The Dp construction uses the inf Zc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/InfZcCoeff.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/InfZcCoeff.lean#L47-L65

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
import Definitions.hex_c8.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_InfZcCoeff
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

theorem UpperTheory.ConvolutionTheory.Dp.infZc :
    UpperTheory.ConvolutionTheory.Dp.InfZc := by sorry
