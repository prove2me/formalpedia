-- Prove2me | Theorems.hex_68.hex_0f.Thm_FD1D_TreeSymmetry_policy_imbalance_swapNodeWithGap
-- name    : FD1D.TreeSymmetry.policy_imbalance_swapNodeWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:48.774234+00:00
-- url     : https://prove2.me/theorems/680f3738-a0ff-41a4-9e40-4d33aea8fb5a
-- title:
--   Tree Symmetry: policy imbalance swap Node With Gap
-- statement:
--   The Tree Symmetry construction uses the policy imbalance swap Node With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L890-L898
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L890-L898

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_imbalance_swapNodeWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a d v =
      -HierarchicalPolicy.imbalance (stateAggregate x) a d v := by sorry
