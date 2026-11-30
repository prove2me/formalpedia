-- Prove2me | Theorems.hex_66.hex_1e.Thm_FD1D_V5_TreeSymmetry_rate_subtreeSwap_zero
-- name    : FD1D.V5.TreeSymmetry.rate_subtreeSwap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:09.326169+00:00
-- url     : https://prove2.me/theorems/661e4caf-46bd-47f0-a103-999b8e47de5b
-- title:
--   Tree Symmetry: rate subtree Swap zero
-- statement:
--   At the first level below `v`, rates follow the child swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L90-L196
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L90-L196

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.rate_subtreeSwap_zero
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) (w : DyadicNode (d + 1)) :
    TreePolicy.rate
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a
        (d + 1) (subtreeSwap v 0 w) =
      TreePolicy.rate (Dynamics.aggregatedInventory x) a (d + 1) w := by sorry
