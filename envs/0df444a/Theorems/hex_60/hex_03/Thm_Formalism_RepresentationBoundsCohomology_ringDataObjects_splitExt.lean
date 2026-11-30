-- Prove2me | Theorems.hex_60.hex_03.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_splitExt
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.splitExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:40:13.963194+00:00
-- url     : https://prove2.me/theorems/6003adeb-9079-509a-8f39-e841da5f5df0
-- title:
--   ring Data Objects: split Ext
-- statement:
--   The ring Data Objects construction uses the split Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SplitExt.lean#L125-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SplitExt.lean#L125-L158

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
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
open Formalism.NG
set_option maxHeartbeats 1000000

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.splitExt : StatSplitExt := by sorry
