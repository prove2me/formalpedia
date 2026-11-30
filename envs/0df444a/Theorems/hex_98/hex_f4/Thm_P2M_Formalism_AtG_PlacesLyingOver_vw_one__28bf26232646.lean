-- Prove2me | Theorems.hex_98.hex_f4.Thm_P2M_Formalism_AtG_PlacesLyingOver_vw_one__28bf26232646
-- name    : P2M_Formalism_AtG_PlacesLyingOver_vw_one__28bf26232646
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:57:31.432294+00:00
-- url     : https://prove2.me/theorems/98f431c6-57ef-580c-9ebd-c0acc5bea5c1
-- title:
--   P2 M Formalism At G Places Lying Over vw one  28bf26232646: P2 M Formalism At G Places Lying Over vw one  28bf26232646
-- statement:
--   The P2 M Formalism At G Places Lying Over vw one  28bf26232646 construction uses the P2 M Formalism At G Places Lying Over vw one  28bf26232646 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/ArithmeticBoundCyclicTwo.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/ArithmeticBoundCyclicTwo.lean#L33-L35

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

theorem P2M_Formalism_AtG_PlacesLyingOver_vw_one__28bf26232646 (w : HeightOneSpectrum (𝓞 K)) : vw w (1 : K) = 0 := by sorry

alias «Formalism».«AtG».«PlacesLyingOver».«vw_one'» := P2M_Formalism_AtG_PlacesLyingOver_vw_one__28bf26232646
