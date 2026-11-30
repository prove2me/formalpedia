-- Prove2me | Theorems.hex_b1.hex_b1.Thm_FD1D_V5_TreeSymmetry_deletionMass_aboveSwap
-- name    : FD1D.V5.TreeSymmetry.deletionMass_aboveSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:55.999991+00:00
-- url     : https://prove2.me/theorems/b1b18131-37bc-52ae-9a22-0733b86ae1f2
-- title:
--   Tree Symmetry: deletion Mass above Swap
-- statement:
--   Deletion masses at and above the swapped node are unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L271-L282
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L271-L282

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.deletionMass_aboveSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a k w =
      TreePolicy.deletionMass
        (Dynamics.aggregatedInventory x) a k w := by sorry
