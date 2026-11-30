-- Prove2me | Theorems.hex_a7.hex_9b.Thm_LateralTheory_EtaleFoundations_SteenPf_leaf_wa_of
-- name    : LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:41.074207+00:00
-- url     : https://prove2.me/theorems/a79bbda6-0db9-5e64-92af-57436c4f7292
-- title:
--   Steen Pf: leaf wa of
-- statement:
--   The Steen Pf construction uses the leaf wa of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L84-L84

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory.EtaleFoundations.SteenPf

theorem LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of (hAW : leaf_aw) : leaf_wa := by sorry
