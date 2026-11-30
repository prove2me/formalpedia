-- Prove2me | Theorems.hex_aa.hex_6c.Thm_FD1D_V5_Transport_stateDyadicMassAt_rootCoefficient
-- name    : FD1D.V5.Transport.stateDyadicMassAt_rootCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:11:59.78509+00:00
-- url     : https://prove2.me/theorems/aa6c965e-8f13-5fa1-8e71-0fea8f08eca1
-- title:
--   Transport: state Dyadic Mass At root Coefficient
-- statement:
--   The Transport construction uses the state Dyadic Mass At root Coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L109-L117
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L109-L117

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_51.hex_3b.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_rootCoefficient

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMassAt_rootCoefficient
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {d k : ℕ} (hdk : d + (k + 1) ≤ L) (v : DyadicNode d) :
    (stateDyadicMassAt a x (d + 1) k (leftChild v)).total -
        (stateDyadicMassAt a x (d + 1) k (rightChild v)).total =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by sorry
