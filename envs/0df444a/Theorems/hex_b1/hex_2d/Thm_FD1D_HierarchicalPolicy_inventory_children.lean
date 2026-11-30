-- Prove2me | Theorems.hex_b1.hex_2d.Thm_FD1D_HierarchicalPolicy_inventory_children
-- name    : FD1D.HierarchicalPolicy.inventory_children
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:25.431915+00:00
-- url     : https://prove2.me/theorems/b12d42ca-407e-5ca7-9dbc-eee19ff216e3
-- title:
--   Hierarchical Policy: inventory children
-- statement:
--   The Hierarchical Policy construction uses the inventory children property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L126-L132
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L126-L132

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.inventory_children (I : AggregatedInventory L m)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    inventory I d v =
      inventory I (d + 1) (leftChild v) +
        inventory I (d + 1) (rightChild v) := by sorry
