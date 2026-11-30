-- Prove2me | Theorems.hex_51.hex_3b.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_rootCoefficient
-- name    : FD1D.HierarchicalDynamics.stateDyadicMassAt_rootCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:02:35.525492+00:00
-- url     : https://prove2.me/theorems/513b6358-830f-5d4f-808f-3aea8799d0f0
-- title:
--   Hierarchical Dynamics: state Dyadic Mass At root Coefficient
-- statement:
--   The root coefficient of every recursive subtree is the concrete policy
--   imbalance at the same node.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L114-L123
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L114-L123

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

theorem FD1D.HierarchicalDynamics.stateDyadicMassAt_rootCoefficient
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    {d k : ℕ} (hdk : d + (k + 1) ≤ L) (v : DyadicNode d) :
    (stateDyadicMassAt a x (d + 1) k (leftChild v)).total -
        (stateDyadicMassAt a x (d + 1) k (rightChild v)).total =
      HierarchicalPolicy.imbalance (aggregatedInventory x) a d v := by sorry
