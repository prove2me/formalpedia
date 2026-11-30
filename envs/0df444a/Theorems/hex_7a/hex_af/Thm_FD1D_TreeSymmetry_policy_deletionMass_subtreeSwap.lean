-- Prove2me | Theorems.hex_7a.hex_af.Thm_FD1D_TreeSymmetry_policy_deletionMass_subtreeSwap
-- name    : FD1D.TreeSymmetry.policy_deletionMass_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:29:37.811054+00:00
-- url     : https://prove2.me/theorems/7aafde59-2ec8-5b60-894f-d65225716a83
-- title:
--   Tree Symmetry: policy deletion Mass subtree Swap
-- statement:
--   Deletion masses at descendant nodes are transported by the swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L786-L798
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L786-L798

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_deletionMass_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a
        ((d + 1) + r) w := by sorry
