-- Prove2me | Theorems.hex_c7.hex_8b.Thm_FD1D_V5_Transport_stateDyadicMass_nodeCoefficient
-- name    : FD1D.V5.Transport.stateDyadicMass_nodeCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:30.998139+00:00
-- url     : https://prove2.me/theorems/c78b4976-6020-4771-a285-b83e0d47718a
-- title:
--   Transport: state Dyadic Mass node Coefficient
-- statement:
--   The Transport construction uses the state Dyadic Mass node Coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L316-L327
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L316-L327

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_3c.hex_c1.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_nodeCoefficient

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMass_nodeCoefficient
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    (i : CompleteHaarNode L) :
    (stateDyadicMass a x).nodeCoefficient i =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a
        i.1.val i.2 := by sorry
