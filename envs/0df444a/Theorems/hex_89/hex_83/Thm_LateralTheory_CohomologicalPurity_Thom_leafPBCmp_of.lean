-- Prove2me | Theorems.hex_89.hex_83.Thm_LateralTheory_CohomologicalPurity_Thom_leafPBCmp_of
-- name    : LateralTheory.CohomologicalPurity.Thom.leafPBCmp_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:20.182007+00:00
-- url     : https://prove2.me/theorems/8983c833-3571-51d6-b58f-675af09e8cc8
-- title:
--   Thom: leaf PBCmp of
-- statement:
--   The Thom construction uses the leaf PBCmp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L29-L32

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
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

theorem LateralTheory.CohomologicalPurity.Thom.leafPBCmp_of (hMap : LeafPBMap) (hAff : LeafAffEqv) : LeafPBCmp := by sorry
