-- Prove2me | Theorems.hex_56.hex_46.Thm_UpperTheory_ConvolutionTheory_Dp_sumT
-- name    : UpperTheory.ConvolutionTheory.Dp.sumT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:01:32.44448+00:00
-- url     : https://prove2.me/theorems/5646441b-2469-54c0-ad61-913d0cf54a1e
-- title:
--   Dp: sum T
-- statement:
--   The Dp construction uses the sum T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ComapIrreducible.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ComapIrreducible.lean#L55-L59

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_9a.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ComapIrreducible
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

theorem UpperTheory.ConvolutionTheory.Dp.sumT :
    UpperTheory.ConvolutionTheory.Dp.SumT := by sorry
