-- Prove2me | Theorems.hex_6c.hex_1a.Thm_Formalism_LFunctionChainParameters_LChain_chain_sizes_eventually
-- name    : Formalism.LFunctionChainParameters.LChain.chain_sizes_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:56:45.112794+00:00
-- url     : https://prove2.me/theorems/6c1a3284-9bd0-510a-b80a-f8649c8bb7a5
-- title:
--   LChain: chain sizes eventually
-- statement:
--   The LChain construction uses the chain sizes eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/PChain.lean#L1639-L1653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/PChain.lean#L1639-L1653

import Definitions.hex_25.hex_bb.Def_Formalism_SizeWindowBrackets_SChain
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.ConditionalMainTheorem Formalism.LFunctionChainParameters.LErr

theorem Formalism.LFunctionChainParameters.LChain.chain_sizes_eventually : ChainSizesTextEv := by sorry
