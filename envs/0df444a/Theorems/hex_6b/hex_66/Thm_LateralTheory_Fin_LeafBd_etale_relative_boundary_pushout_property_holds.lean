-- Prove2me | Theorems.hex_6b.hex_66.Thm_LateralTheory_Fin_LeafBd_etale_relative_boundary_pushout_property_holds
-- name    : LateralTheory.Fin.LeafBd.etale_relative_boundary_pushout_property_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:41.159698+00:00
-- url     : https://prove2.me/theorems/6b66b138-8658-5d04-9a64-e1ec7e1a163f
-- title:
--   Leaf Bd: etale relative boundary pushout property holds
-- statement:
--   The Leaf Bd construction uses the etale relative boundary pushout property holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafBd.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafBd.lean#L16-L17

import Definitions.hex_7e.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMonoPf
import Definitions.hex_0b.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPushPf
import Definitions.hex_f0.hex_ea.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGoodPf
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Definitions.hex_e4.hex_7e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGenPf
import Definitions.hex_c1.hex_14.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgHomPf
import Definitions.hex_e2.hex_ca.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgPf
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
import Definitions.hex_d2.hex_d7.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafBd

theorem LateralTheory.Fin.LeafBd.etale_relative_boundary_pushout_property_holds : LateralTheory.CohomologicalPurity.Bd.LeafPush := by sorry
