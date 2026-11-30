-- Prove2me | Theorems.hex_ae.hex_3a.Thm_FD1D_HierarchicalDynamics_stateActualCost_pointwise
-- name    : FD1D.HierarchicalDynamics.stateActualCost_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:37.941915+00:00
-- url     : https://prove2.me/theorems/ae3a7f2e-98cc-570e-8498-f2de87ce5ffe
-- title:
--   Hierarchical Dynamics: state Actual Cost pointwise
-- statement:
--   Spatial's actual occupied-point selector satisfies the same one-cell
--   pointwise hypothesis for the concrete hierarchical deletion rule.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L435-L457
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L435-L457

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

theorem FD1D.HierarchicalDynamics.stateActualCost_pointwise
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m) :
    C.expectedActualDistance (stateDyadicMass a C.countState) fallback ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        cdfTransportArea
          (haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L))
            (stateHaarCoefficient a C.countState)) := by sorry
