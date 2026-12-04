-- Prove2me | Theorems.hex_c0.hex_70.Thm_P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff
-- name    : P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:35:15.339025+00:00
-- url     : https://prove2.me/theorems/c070b62b-2702-5115-abce-239a72dea0fc
-- title:
--   P2 M Global Theory Pi Counts card Cs  04123e270bff: P2 M Global Theory Pi Counts card Cs  04123e270bff
-- statement:
--   The P2 M Global Theory Pi Counts card Cs  04123e270bff construction uses the P2 M Global Theory Pi Counts card Cs  04123e270bff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridParamRegularCardMinusCount.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridParamRegularCardMinusCount.lean#L48-L62

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_14.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Finset
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.PiCounts
variable {G : GridData}

theorem P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff (hm : G.NearMid) (hs : 1 ≤ G.s) (hg : G.s < G.ga) {i : ℕ} (hi : i ≤ G.m) :
    ((Icc (G.m - i + 1) G.m).biUnion G.blockC').card = i * (G.s - 1) := by sorry

alias «GlobalTheory».«PiCounts».«card_Cs'» := P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff
