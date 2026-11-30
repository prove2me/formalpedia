-- Prove2me | Theorems.hex_84.hex_e7.Thm_LateralTheory_EtaleFoundations_SteenPf_leaf_wa_of_aw
-- name    : LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of_aw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:23.915666+00:00
-- url     : https://prove2.me/theorems/84e7bed2-14c6-5fa9-83f9-dfb75b9991ec
-- title:
--   Steen Pf: leaf wa of aw
-- statement:
--   The Steen Pf construction uses the leaf wa of aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L78-L80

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
open LateralTheory.EtaleFoundations.SteenPf LateralTheory.EtaleFoundations.SteenPf.WaPf

theorem LateralTheory.EtaleFoundations.SteenPf.leaf_wa_of_aw (hAW : leaf_aw) : leaf_wa := by sorry
