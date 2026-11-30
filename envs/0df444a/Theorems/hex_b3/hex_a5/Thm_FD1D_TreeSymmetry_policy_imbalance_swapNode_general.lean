-- Prove2me | Theorems.hex_b3.hex_a5.Thm_FD1D_TreeSymmetry_policy_imbalance_swapNode_general
-- name    : FD1D.TreeSymmetry.policy_imbalance_swapNode_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:18.492536+00:00
-- url     : https://prove2.me/theorems/b3a5ad54-d3bc-4c3b-bc4b-854c6dadab0a
-- title:
--   Tree Symmetry: policy imbalance swap Node general
-- statement:
--   The Tree Symmetry construction uses the policy imbalance swap Node general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L930-L937
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L930-L937

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_imbalance_swapNode_general
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwap hdL v x)) a d v =
      -HierarchicalPolicy.imbalance (stateAggregate x) a d v := by sorry
