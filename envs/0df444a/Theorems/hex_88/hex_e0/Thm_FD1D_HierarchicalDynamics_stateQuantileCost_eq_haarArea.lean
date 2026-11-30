-- Prove2me | Theorems.hex_88.hex_e0.Thm_FD1D_HierarchicalDynamics_stateQuantileCost_eq_haarArea
-- name    : FD1D.HierarchicalDynamics.stateQuantileCost_eq_haarArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:59:33.664813+00:00
-- url     : https://prove2.me/theorems/88e077d4-4a08-582c-b5dc-8de720341629
-- title:
--   Hierarchical Dynamics: state Quantile Cost eq haar Area
-- statement:
--   The continuous quantile cost is the CDF area of the canonical concrete
--   Haar combination.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L405-L414
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L405-L414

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

theorem FD1D.HierarchicalDynamics.stateQuantileCost_eq_haarArea
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateQuantileCost a ha hm x =
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) (stateHaarCoefficient a x)) := by sorry
