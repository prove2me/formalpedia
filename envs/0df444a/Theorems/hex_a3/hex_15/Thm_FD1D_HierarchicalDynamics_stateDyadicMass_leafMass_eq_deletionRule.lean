-- Prove2me | Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
-- name    : FD1D.HierarchicalDynamics.stateDyadicMass_leafMass_eq_deletionRule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:02:52.25544+00:00
-- url     : https://prove2.me/theorems/a3157aaf-bfb4-4d25-8822-b529b9bc2297
-- title:
--   Hierarchical Dynamics: state Dyadic Mass leaf Mass eq deletion Rule
-- statement:
--   Every indexed leaf mass of the concrete dyadic tree is exactly the
--   probability assigned by the concrete deletion rule.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L224-L235
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L224-L235

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.stateDyadicMass_leafMass_eq_deletionRule
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateDyadicMass a x).leafMass w =
      (deletionRule a ha hm).prob x w := by sorry
