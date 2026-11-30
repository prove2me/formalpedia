-- Prove2me | Theorems.hex_d4.hex_cf.Thm_P2M_Formalism_AtG_PlacesLyingOver_vw_pow__9924e0b1be45
-- name    : P2M_Formalism_AtG_PlacesLyingOver_vw_pow__9924e0b1be45
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:03:51.1969+00:00
-- url     : https://prove2.me/theorems/d4cf287c-11d9-5798-ae52-5982bba66c75
-- title:
--   P2 M Formalism At G Places Lying Over vw pow  9924e0b1be45: P2 M Formalism At G Places Lying Over vw pow  9924e0b1be45
-- statement:
--   The P2 M Formalism At G Places Lying Over vw pow  9924e0b1be45 construction uses the P2 M Formalism At G Places Lying Over vw pow  9924e0b1be45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/ArithmeticBoundCyclicTwo.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/ArithmeticBoundCyclicTwo.lean#L37-L44

import Mathlib
import Definitions.hex_d6.hex_5d.Def_Formalism_LocalToGlobal_ExponentGrids_SecondComplementClosedValuation
import Definitions.hex_dd.hex_1a.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_NormaliserValuationBound
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Definitions.hex_af.hex_25.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_ArithmeticBoundCyclicTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl PlOver)
open Formalism.CG (HCdeg HCDplus HCDminus)
open Formalism.D5 (PhiSet E0)
open Formalism.LFunctionChainParameters.characterSumData (ArithData)
open Formalism.RankGapBounds.WeightedMeanData (Consts)
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LChain6
open Formalism.LFunctionChainParameters.LBrDiv (plOf TypePrimeCostDeviationBound)
noncomputable section
open Formalism Formalism.AtG
open Formalism.AtG.PlacesLyingOver
open Formalism.DivisionValues.PlaceSumConjugation
variable {K : Type} [Field K] [NumberField K]

theorem P2M_Formalism_AtG_PlacesLyingOver_vw_pow__9924e0b1be45 (w : HeightOneSpectrum (𝓞 K)) (a : K) (ha : a ≠ 0) (n : ℕ) :
    vw w (a ^ n) = (n : ℤ) * vw w a := by sorry

alias «Formalism».«AtG».«PlacesLyingOver».«vw_pow'» := P2M_Formalism_AtG_PlacesLyingOver_vw_pow__9924e0b1be45
