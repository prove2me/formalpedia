-- Prove2me | Theorems.hex_9a.hex_8c.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_haarSeries_eq
-- name    : FD1D.HierarchicalDynamics.stateDyadicMass_haarSeries_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:02:58.878056+00:00
-- url     : https://prove2.me/theorems/9a8c341c-107f-433d-9f62-6132932ff927
-- title:
--   Hierarchical Dynamics: state Dyadic Mass haar Series eq
-- statement:
--   The recursive Haar series of the concrete policy is the canonical
--   complete-tree tent combination with the policy imbalances as coefficients.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L340-L352
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L340-L352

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

theorem FD1D.HierarchicalDynamics.stateDyadicMass_haarSeries_eq
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).haarSeries z =
      haarCombination (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        (fun i : CompleteHaarNode L => HierarchicalPolicy.imbalance
          (aggregatedInventory x) a i.1.val i.2) z := by sorry
