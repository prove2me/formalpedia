-- Prove2me | Theorems.hex_6e.hex_90.Thm_LateralTheory_E_LeafTw0TwFreePf_LeafTw0TwFree_of
-- name    : LateralTheory.E.LeafTw0TwFreePf.LeafTw0TwFree_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:42.795487+00:00
-- url     : https://prove2.me/theorems/6e90ec11-c2ec-556e-9bd7-c92f665f56de
-- title:
--   Leaf Tw0 Tw Free Pf: Leaf Tw0 Tw Free of
-- statement:
--   The Leaf Tw0 Tw Free Pf construction uses the Leaf Tw0 Tw Free of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0TwFreeOf.lean#L26-L54

import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Definitions.hex_46.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0TwFreeOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0TwFreePf

theorem LateralTheory.E.LeafTw0TwFreePf.LeafTw0TwFree_of : LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0TwFree := by sorry
