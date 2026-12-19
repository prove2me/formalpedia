-- Prove2me | Theorems.hex_ce.hex_65.Thm_UpperTheory_ConvolutionTheory_Dp_sSatIff
-- name    : UpperTheory.ConvolutionTheory.Dp.sSatIff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:12:20.956024+00:00
-- url     : https://prove2.me/theorems/ce653dda-1c76-547a-895a-28fce0fecd21
-- title:
--   Dp: s Sat Iff
-- statement:
--   The Dp construction uses the s Sat Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatIff.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatIff.lean#L12-L20

import Definitions.hex_0a.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SatIff
import Definitions.hex_16.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
import Definitions.hex_85.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatUnit
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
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

theorem UpperTheory.ConvolutionTheory.Dp.sSatIff :
    UpperTheory.ConvolutionTheory.Dp.SSatIff := by sorry
