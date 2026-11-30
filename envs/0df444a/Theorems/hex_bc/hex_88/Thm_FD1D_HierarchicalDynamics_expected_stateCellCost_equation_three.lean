-- Prove2me | Theorems.hex_bc.hex_88.Thm_FD1D_HierarchicalDynamics_expected_stateCellCost_equation_three
-- name    : FD1D.HierarchicalDynamics.expected_stateCellCost_equation_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:03:38.097624+00:00
-- url     : https://prove2.me/theorems/bc882d1d-d627-57e8-968f-908a7c0a5b4e
-- title:
--   Hierarchical Dynamics: expected state Cell Cost equation three
-- statement:
--   Equation (3) specialized to the concrete selected-cell endpoint cost.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L582-L602
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L582-L602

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

theorem FD1D.HierarchicalDynamics.expected_stateCellCost_equation_three
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hsym : ∀ i j : CompleteHaarNode L, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω =>
          stateHaarCoefficient a (state ω) i *
            stateHaarCoefficient a (state ω) j)) :
    μ.expect (fun ω => stateCellCost a ha hm (state ω)) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            (μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
              1 / (m : ℝ) ^ 2) := by sorry
