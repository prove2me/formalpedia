-- Prove2me | Theorems.hex_53.hex_db.Thm_UpperTheory_ConvolutionTheory_Dp_twSummand
-- name    : UpperTheory.ConvolutionTheory.Dp.twSummand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:02:43.662641+00:00
-- url     : https://prove2.me/theorems/53db4ed9-52a6-5025-a97d-aaed75f9a933
-- title:
--   Dp: tw Summand
-- statement:
--   The Dp construction uses the tw Summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/TwSummand.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/TwSummand.lean#L51-L59

import Definitions.hex_f4.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Definitions.hex_0e.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwSummand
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

theorem UpperTheory.ConvolutionTheory.Dp.twSummand :
    UpperTheory.ConvolutionTheory.Dp.TwSummand := by sorry
