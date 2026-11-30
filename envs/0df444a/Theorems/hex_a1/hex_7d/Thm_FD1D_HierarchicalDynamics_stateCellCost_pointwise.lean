-- Prove2me | Theorems.hex_a1.hex_7d.Thm_FD1D_HierarchicalDynamics_stateCellCost_pointwise
-- name    : FD1D.HierarchicalDynamics.stateCellCost_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:11.694541+00:00
-- url     : https://prove2.me/theorems/a17d26e4-cc51-46c1-a1fa-c8715812cba9
-- title:
--   Hierarchical Dynamics: state Cell Cost pointwise
-- statement:
--   Pointwise transport-cost hypothesis used by equation (3).
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L417-L431
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L417-L431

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

theorem FD1D.HierarchicalDynamics.stateCellCost_pointwise
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateCellCost a ha hm x ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) (stateHaarCoefficient a x)) := by sorry
