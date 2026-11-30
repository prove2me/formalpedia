-- Prove2me | Theorems.hex_d5.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_chain_from_primitive_data
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_from_primitive_data
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:40:51.821802+00:00
-- url     : https://prove2.me/theorems/d59a1c3b-f133-4019-90bc-42335238edbd
-- title:
--   ring Data Objects: chain from primitive data
-- statement:
--   The ring Data Objects construction uses the chain from primitive data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ChainWithExtensionOfSplit.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/ChainWithExtensionOfSplit.lean#L12-L29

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

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.chain_from_primitive_data : ChainFromPrimitiveData := by sorry
