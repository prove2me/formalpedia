-- Prove2me | Theorems.hex_ca.hex_f4.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_move_count
-- name    : FD1D.HierarchicalDynamics.aggregatedInventory_move_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:14:54.837591+00:00
-- url     : https://prove2.me/theorems/caf468b2-90d2-44a9-9787-6f7ca86cd1b5
-- title:
--   Hierarchical Dynamics: aggregated Inventory move count
-- statement:
--   Concrete aggregated count update at every node.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L412-L422
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L412-L422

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

theorem FD1D.HierarchicalDynamics.aggregatedInventory_move_count
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory (InventoryState.move x deleted arrived)).count d v =
      updateCount ((aggregatedInventory x).count d v)
        (inBlock (leafBlock hdL v) deleted)
        (inBlock (leafBlock hdL v) arrived) := by sorry
