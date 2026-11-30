-- Prove2me | Theorems.hex_ac.hex_64.Thm_LateralTheory_CohomologicalPurity_Bd_LeafPush_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafPush_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:18.67276+00:00
-- url     : https://prove2.me/theorems/ac646626-57c0-542f-b3f5-0c206b720674
-- title:
--   Bd: Leaf Push of
-- statement:
--   The Bd construction uses the Leaf Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/PresSheafify.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/PresSheafify.lean#L59-L62

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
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
open LateralTheory.CohomologicalPurity.Bd.PushPf

theorem LateralTheory.CohomologicalPurity.Bd.LeafPush_of : LateralTheory.CohomologicalPurity.Bd.LeafPush := by sorry
