-- Prove2me | Theorems.hex_4c.hex_9f.Thm_FD1D_HierarchicalDynamics_concrete_nodeCoefficient_crossTerm_symmetry_of_swapInvariant
-- name    : FD1D.HierarchicalDynamics.concrete_nodeCoefficient_crossTerm_symmetry_of_swapInvariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:11.944915+00:00
-- url     : https://prove2.me/theorems/4c9f1146-5104-5424-80e8-0e0be691c3b8
-- title:
--   Hierarchical Dynamics: concrete node Coefficient cross Term symmetry of swap Invariant
-- statement:
--   Cross-term symmetry for the canonical node coefficients of the concrete
--   dyadic mass.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L155-L174
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L155-L174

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

theorem FD1D.HierarchicalDynamics.concrete_nodeCoefficient_crossTerm_symmetry_of_swapInvariant
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (TreeSymmetry.inventorySwap d.isLt v)) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          (stateDyadicMass a x).nodeCoefficient i *
            (stateDyadicMass a x).nodeCoefficient j) := by sorry
