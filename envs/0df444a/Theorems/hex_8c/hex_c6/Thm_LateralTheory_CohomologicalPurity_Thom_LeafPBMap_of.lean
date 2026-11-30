-- Prove2me | Theorems.hex_8c.hex_c6.Thm_LateralTheory_CohomologicalPurity_Thom_LeafPBMap_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafPBMap_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:27.288845+00:00
-- url     : https://prove2.me/theorems/8cc61a61-755e-4ba1-82f5-6cacf9e8ce72
-- title:
--   Thom: Leaf PBMap of
-- statement:
--   The Thom construction uses the Leaf PBMap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBMapPf.lean#L189-L191

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafPBMap_of : LeafPBMap := by sorry
