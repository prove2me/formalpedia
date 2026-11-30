-- Prove2me | Theorems.hex_b4.hex_fe.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_chain_with_extension_of_split
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_with_extension_of_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:25.252363+00:00
-- url     : https://prove2.me/theorems/b4fe9b67-0ab0-54af-9099-8fa23f67f277
-- title:
--   ring Data Objects: chain with extension of split
-- statement:
--   The ring Data Objects construction uses the chain with extension of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ChainWithExtensionOfSplit.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ChainWithExtensionOfSplit.lean#L31-L54

import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_with_extension_of_split (hE : StatSplitExt) : ChainWithExtension := by sorry
