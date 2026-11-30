-- Prove2me | Theorems.hex_6d.hex_a0.Thm_FD1D_V5_TreeSymmetry_deletionMass_leafSwap
-- name    : FD1D.V5.TreeSymmetry.deletionMass_leafSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:23:41.1917+00:00
-- url     : https://prove2.me/theorems/6da03323-5ed6-5d38-b2ea-255088e6d986
-- title:
--   Tree Symmetry: deletion Mass leaf Swap
-- statement:
--   The Tree Symmetry construction uses the deletion Mass leaf Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L372-L382
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L372-L382

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.deletionMass_leafSwap
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    (w : DyadicNode L) :
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventorySwap hdL v x)) a L
        (leafSwap hdL v w) =
      TreePolicy.deletionMass (Dynamics.aggregatedInventory x) a L w := by sorry
