-- Prove2me | Theorems.hex_5a.hex_cd.Thm_FD1D_TreeSymmetry_policy_hazard_subtreeSwap
-- name    : FD1D.TreeSymmetry.policy_hazard_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:10.433846+00:00
-- url     : https://prove2.me/theorems/5acd4a3b-5479-4dde-8f2b-559bde82c9b8
-- title:
--   Tree Symmetry: policy hazard subtree Swap
-- statement:
--   Hazards at every descendant node are transported by the tree swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L705-L771
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L705-L771

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_hazard_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    HierarchicalPolicy.hazard
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      HierarchicalPolicy.hazard (stateAggregate x) a
        ((d + 1) + r) w := by sorry
