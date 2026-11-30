-- Prove2me | Theorems.hex_4a.hex_c0.Thm_FD1D_V5_TreeSymmetry_deletionMass_subtreeSwap
-- name    : FD1D.V5.TreeSymmetry.deletionMass_subtreeSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:36:59.195513+00:00
-- url     : https://prove2.me/theorems/4ac009a0-c4f8-4337-923e-a5dd502ae1b1
-- title:
--   Tree Symmetry: deletion Mass subtree Swap
-- statement:
--   Deletion masses at descendants are transported by the subtree swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L285-L298
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L285-L298

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.deletionMass_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      TreePolicy.deletionMass (Dynamics.aggregatedInventory x) a
        ((d + 1) + r) w := by sorry
