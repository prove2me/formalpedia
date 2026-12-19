-- Prove2me | Theorems.hex_6f.hex_bc.Thm_UpperTheory_ConvolutionTheory_Dp_atInj
-- name    : UpperTheory.ConvolutionTheory.Dp.atInj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:24:03.986484+00:00
-- url     : https://prove2.me/theorems/6fbc65b4-19d5-5913-b400-06feeefa13ca
-- title:
--   Dp: at Inj
-- statement:
--   The Dp construction uses the at Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/AtInj.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/AtInj.lean#L14-L28

import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_84.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
import Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_8a.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_AtInj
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

theorem UpperTheory.ConvolutionTheory.Dp.atInj :
    UpperTheory.ConvolutionTheory.Dp.AtInj := by sorry
