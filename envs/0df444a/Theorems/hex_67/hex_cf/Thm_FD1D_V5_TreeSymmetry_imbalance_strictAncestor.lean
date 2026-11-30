-- Prove2me | Theorems.hex_67.hex_cf.Thm_FD1D_V5_TreeSymmetry_imbalance_strictAncestor
-- name    : FD1D.V5.TreeSymmetry.imbalance_strictAncestor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:01.95407+00:00
-- url     : https://prove2.me/theorems/67cff46b-d818-5a21-bc61-a9b5a8d9924b
-- title:
--   Tree Symmetry: imbalance strict Ancestor
-- statement:
--   A strict ancestor's deletion imbalance is unchanged.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L322-L332
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L322-L332

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.imbalance_strictAncestor
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a k w =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a k w := by sorry
