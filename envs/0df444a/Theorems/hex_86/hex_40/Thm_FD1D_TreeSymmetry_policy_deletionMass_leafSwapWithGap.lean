-- Prove2me | Theorems.hex_86.hex_40.Thm_FD1D_TreeSymmetry_policy_deletionMass_leafSwapWithGap
-- name    : FD1D.TreeSymmetry.policy_deletionMass_leafSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:47.032529+00:00
-- url     : https://prove2.me/theorems/8640a422-3309-450e-8876-affef84944b4
-- title:
--   Tree Symmetry: policy deletion Mass leaf Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the policy deletion Mass leaf Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L878-L888
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L878-L888

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.policy_deletionMass_leafSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a L
        (leafSwapWithGap v r hlevel w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a L w := by sorry
