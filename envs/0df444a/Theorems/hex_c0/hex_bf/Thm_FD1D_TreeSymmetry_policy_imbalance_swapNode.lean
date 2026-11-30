-- Prove2me | Theorems.hex_c0.hex_bf.Thm_FD1D_TreeSymmetry_policy_imbalance_swapNode
-- name    : FD1D.TreeSymmetry.policy_imbalance_swapNode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:18.2272+00:00
-- url     : https://prove2.me/theorems/c0bfbcb2-87e0-47b3-89cc-2056b9ea4683
-- title:
--   Tree Symmetry: policy imbalance swap Node
-- statement:
--   The Haar-type deletion coefficient at the swapped node changes sign.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L801-L818
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L801-L818

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_imbalance_swapNode
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a d v =
      -HierarchicalPolicy.imbalance (stateAggregate x) a d v := by sorry
