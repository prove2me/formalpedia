-- Prove2me | Theorems.hex_56.hex_1a.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNode
-- name    : FD1D.V5.TreeSymmetry.imbalance_swapNode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:02:05.371377+00:00
-- url     : https://prove2.me/theorems/561a5adc-e78a-404c-af1d-321fb7fe76c0
-- title:
--   Tree Symmetry: imbalance swap Node
-- statement:
--   The fixed-label deletion imbalance at the swapped node changes sign.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L301-L319
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L301-L319

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.imbalance_swapNode
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a d v =
      -TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by sorry
