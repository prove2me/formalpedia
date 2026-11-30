-- Prove2me | Theorems.hex_ad.hex_eb.Thm_FD1D_HierarchicalDynamics_concrete_haar_crossTerm_symmetry_of_swapInvariant
-- name    : FD1D.HierarchicalDynamics.concrete_haar_crossTerm_symmetry_of_swapInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:10.712692+00:00
-- url     : https://prove2.me/theorems/adeb2198-9fa0-4209-8708-058dbbbd349c
-- title:
--   Hierarchical Dynamics: concrete haar cross Term symmetry of swap Invariant
-- statement:
--   The exact `stateHaarCoefficient` symmetry premise used by
--   `transport_cost_equation_three`, for any law invariant under every child
--   swap.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L179-L192
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L179-L192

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

theorem FD1D.HierarchicalDynamics.concrete_haar_crossTerm_symmetry_of_swapInvariant
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          stateHaarCoefficient a x i * stateHaarCoefficient a x j) := by sorry
