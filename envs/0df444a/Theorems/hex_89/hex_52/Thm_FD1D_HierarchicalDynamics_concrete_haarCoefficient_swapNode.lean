-- Prove2me | Theorems.hex_89.hex_52.Thm_FD1D_HierarchicalDynamics_concrete_haarCoefficient_swapNode
-- name    : FD1D.HierarchicalDynamics.concrete_haarCoefficient_swapNode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:12.597755+00:00
-- url     : https://prove2.me/theorems/895204eb-9142-5cb8-806a-423f8c49e795
-- title:
--   Hierarchical Dynamics: concrete haar Coefficient swap Node
-- statement:
--   Swapping the children of `i` negates its concrete Haar coefficient.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L127-L137
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L127-L137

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
open FD1D.HierarchicalDynamics

theorem FD1D.HierarchicalDynamics.concrete_haarCoefficient_swapNode
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (i : CompleteHaarNode L)
    (x : InventoryState (DyadicNode L) m) :
    (stateDyadicMass a
        (TreeSymmetry.inventorySwap i.1.isLt i.2 x)).nodeCoefficient i =
      -(stateDyadicMass a x).nodeCoefficient i := by sorry
