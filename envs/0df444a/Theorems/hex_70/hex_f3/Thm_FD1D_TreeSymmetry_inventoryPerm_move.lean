-- Prove2me | Theorems.hex_70.hex_f3.Thm_FD1D_TreeSymmetry_inventoryPerm_move
-- name    : FD1D.TreeSymmetry.inventoryPerm_move
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:17.502777+00:00
-- url     : https://prove2.me/theorems/70f34f0f-822b-50ba-99f7-c201db64c4d7
-- title:
--   Tree Symmetry: inventory Perm move
-- statement:
--   The Tree Symmetry construction uses the inventory Perm move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L951-L969
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L951-L969

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.inventoryPerm_move
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) (x : InventoryState ι m) (deleted arrived : ι) :
    inventoryPerm e (InventoryState.move x deleted arrived) =
      InventoryState.move (inventoryPerm e x) (e deleted) (e arrived) := by sorry
