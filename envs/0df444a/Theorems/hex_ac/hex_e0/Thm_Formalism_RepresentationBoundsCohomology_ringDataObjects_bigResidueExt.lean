-- Prove2me | Theorems.hex_ac.hex_e0.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bigResidueExt
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.bigResidueExt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:19:08.322512+00:00
-- url     : https://prove2.me/theorems/ace02fc5-7023-48ee-8ddf-761c90b4be10
-- title:
--   ring Data Objects: big Residue Ext
-- statement:
--   The ring Data Objects construction uses the big Residue Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/BigRes.lean#L140-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/BigRes.lean#L140-L154

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Definitions.hex_ac.hex_09.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_BigRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical Polynomial
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.bigResidueExt : StatBigResidueExt := by sorry
