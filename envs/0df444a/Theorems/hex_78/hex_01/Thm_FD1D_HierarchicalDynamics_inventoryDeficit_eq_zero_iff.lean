-- Prove2me | Theorems.hex_78.hex_01.Thm_FD1D_HierarchicalDynamics_inventoryDeficit_eq_zero_iff
-- name    : FD1D.HierarchicalDynamics.inventoryDeficit_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:23:08.744359+00:00
-- url     : https://prove2.me/theorems/7801b2f7-30f2-407b-a37b-3ac28bb80867
-- title:
--   Hierarchical Dynamics: inventory Deficit eq zero iff
-- statement:
--   The Hierarchical Dynamics construction uses the inventory Deficit eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L109-L133
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L109-L133

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.inventoryDeficit_eq_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (x y : InventoryState ι m) :
    inventoryDeficit x y = 0 ↔ x = y := by sorry
