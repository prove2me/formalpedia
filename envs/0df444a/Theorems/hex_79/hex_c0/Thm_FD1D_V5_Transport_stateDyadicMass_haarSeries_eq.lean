-- Prove2me | Theorems.hex_79.hex_c0.Thm_FD1D_V5_Transport_stateDyadicMass_haarSeries_eq
-- name    : FD1D.V5.Transport.stateDyadicMass_haarSeries_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:36.668661+00:00
-- url     : https://prove2.me/theorems/79c06c0e-6121-5cf7-b62b-183fc64f4557
-- title:
--   Transport: state Dyadic Mass haar Series eq
-- statement:
--   The Transport construction uses the state Dyadic Mass haar Series eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L336-L347
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L336-L347

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_9a.hex_8c.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_haarSeries_eq

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMass_haarSeries_eq
    (a : ℝ) (x : InventoryState (DyadicNode L) m)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).haarSeries z =
      haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L))
        (stateHaarCoefficient a x) z := by sorry
