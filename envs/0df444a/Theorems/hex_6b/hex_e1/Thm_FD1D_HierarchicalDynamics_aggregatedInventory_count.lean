-- Prove2me | Theorems.hex_6b.hex_e1.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_count
-- name    : FD1D.HierarchicalDynamics.aggregatedInventory_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:35:36.129599+00:00
-- url     : https://prove2.me/theorems/6be115cb-b87d-4c60-95d3-f32470cfc28b
-- title:
--   Hierarchical Dynamics: aggregated Inventory count
-- statement:
--   The Hierarchical Dynamics construction uses the aggregated Inventory count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L47-L53
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L47-L53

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

theorem FD1D.HierarchicalDynamics.aggregatedInventory_count
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory x).count d v =
      ∑ w ∈ leafBlock hdL v, x.1 w := by sorry
