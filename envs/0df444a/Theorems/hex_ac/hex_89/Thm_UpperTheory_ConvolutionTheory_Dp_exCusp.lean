-- Prove2me | Theorems.hex_ac.hex_89.Thm_UpperTheory_ConvolutionTheory_Dp_exCusp
-- name    : UpperTheory.ConvolutionTheory.Dp.exCusp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:19:18.034333+00:00
-- url     : https://prove2.me/theorems/ac89f00c-a9f3-51fa-9b3c-c3a9d071a55b
-- title:
--   Dp: ex Cusp
-- statement:
--   The Dp construction uses the ex Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ExCusp.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ExCusp.lean#L10-L17

import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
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

theorem UpperTheory.ConvolutionTheory.Dp.exCusp :
    UpperTheory.ConvolutionTheory.Dp.ExCusp := by sorry
