-- Prove2me | Theorems.hex_95.hex_96.Thm_FD1D_HierarchicalDynamics_concrete_stationary_haar_crossTerm_symmetry
-- name    : FD1D.HierarchicalDynamics.concrete_stationary_haar_crossTerm_symmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:00.513653+00:00
-- url     : https://prove2.me/theorems/95967c1b-09af-4235-871d-a7af607ad684
-- title:
--   Hierarchical Dynamics: concrete stationary haar cross Term symmetry
-- statement:
--   The concrete stationary law satisfies the complete Haar cross-term
--   symmetry premise in `transport_cost_equation_three`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L196-L209
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean#L196-L209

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

theorem FD1D.HierarchicalDynamics.concrete_stationary_haar_crossTerm_symmetry
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hirr : (kernel (L := L) (m := m) a ha hm).Irreducible)
    (hstationary : (kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          stateHaarCoefficient a x i * stateHaarCoefficient a x j) := by sorry
