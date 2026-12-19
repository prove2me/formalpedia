-- Prove2me | Theorems.hex_6e.hex_ea.Thm_UpperTheory_ConvolutionTheory_Dp_parEx
-- name    : UpperTheory.ConvolutionTheory.Dp.parEx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:51:26.713845+00:00
-- url     : https://prove2.me/theorems/6eeaff61-6934-5882-85e7-69885e6e0737
-- title:
--   Dp: par Ex
-- statement:
--   The Dp construction uses the par Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ParEx.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ParEx.lean#L13-L21

import Definitions.hex_c4.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SInfEx
import Definitions.hex_e2.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatEx
import Definitions.hex_85.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatUnit
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_95.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ASmooth
import Definitions.hex_04.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ParEx
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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

theorem UpperTheory.ConvolutionTheory.Dp.parEx :
    UpperTheory.ConvolutionTheory.ParEx := by sorry
