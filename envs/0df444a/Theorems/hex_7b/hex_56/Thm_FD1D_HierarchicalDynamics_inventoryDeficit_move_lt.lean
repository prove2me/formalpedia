-- Prove2me | Theorems.hex_7b.hex_56.Thm_FD1D_HierarchicalDynamics_inventoryDeficit_move_lt
-- name    : FD1D.HierarchicalDynamics.inventoryDeficit_move_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:23:56.081075+00:00
-- url     : https://prove2.me/theorems/7b56a35b-6525-4891-9640-cb2a371da5bd
-- title:
--   Hierarchical Dynamics: inventory Deficit move lt
-- statement:
--   The Hierarchical Dynamics construction uses the inventory Deficit move lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L166-L207
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L166-L207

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

theorem FD1D.HierarchicalDynamics.inventoryDeficit_move_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (x y : InventoryState ι m) {deleted arrived : ι}
    (harrived : x.1 arrived < y.1 arrived)
    (hdeleted : y.1 deleted < x.1 deleted) :
    inventoryDeficit (InventoryState.move x deleted arrived) y <
      inventoryDeficit x y := by sorry
