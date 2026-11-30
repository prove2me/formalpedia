-- Prove2me | Theorems.hex_66.hex_29.Thm_FD1D_TreeSymmetry_inventoryPerm_eq_inventoryStatePerm
-- name    : FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:58.692746+00:00
-- url     : https://prove2.me/theorems/66295f30-832f-54b6-acc6-8798676c6469
-- title:
--   Tree Symmetry: inventory Perm eq inventory State Perm
-- statement:
--   The inventory lift used by the symmetry module agrees with the canonical
--   lift used by refreshed initialization.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L80-L88
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L80-L88

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) :
    inventoryPerm (m := m) e = inventoryStatePerm (m := m) e := by sorry
