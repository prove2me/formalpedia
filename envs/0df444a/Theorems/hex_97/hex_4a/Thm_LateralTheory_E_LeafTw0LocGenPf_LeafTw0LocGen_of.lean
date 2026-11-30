-- Prove2me | Theorems.hex_97.hex_4a.Thm_LateralTheory_E_LeafTw0LocGenPf_LeafTw0LocGen_of
-- name    : LateralTheory.E.LeafTw0LocGenPf.LeafTw0LocGen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:03:35.014648+00:00
-- url     : https://prove2.me/theorems/974a7975-f94a-4cd5-9e59-805ac077ce73
-- title:
--   Leaf Tw0 Loc Gen Pf: Leaf Tw0 Loc Gen of
-- statement:
--   The Leaf Tw0 Loc Gen Pf construction uses the Leaf Tw0 Loc Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L50-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L50-L84

import Definitions.hex_e4.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_Geo
import Definitions.hex_49.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocGenOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPf
open LateralTheory.E.LeafTw0LocGenPfA LateralTheory.E.LeafTw0LocGenPfB

theorem LateralTheory.E.LeafTw0LocGenPf.LeafTw0LocGen_of : LateralTheory.E.LeafTw0LocSplitPf.LeafTw0LocGen := by sorry
