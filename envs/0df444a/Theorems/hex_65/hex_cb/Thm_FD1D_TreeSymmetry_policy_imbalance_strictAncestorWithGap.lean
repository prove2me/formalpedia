-- Prove2me | Theorems.hex_65.hex_cb.Thm_FD1D_TreeSymmetry_policy_imbalance_strictAncestorWithGap
-- name    : FD1D.TreeSymmetry.policy_imbalance_strictAncestorWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:09.92505+00:00
-- url     : https://prove2.me/theorems/65cbaff9-ff2e-4e67-8eee-0ee6bb934e33
-- title:
--   Tree Symmetry: policy imbalance strict Ancestor With Gap
-- statement:
--   The Tree Symmetry construction uses the policy imbalance strict Ancestor With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L900-L909
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L900-L909

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_imbalance_strictAncestorWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a k w =
      HierarchicalPolicy.imbalance (stateAggregate x) a k w := by sorry
