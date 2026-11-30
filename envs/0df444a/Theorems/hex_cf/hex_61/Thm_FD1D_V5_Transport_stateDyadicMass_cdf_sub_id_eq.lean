-- Prove2me | Theorems.hex_cf.hex_61.Thm_FD1D_V5_Transport_stateDyadicMass_cdf_sub_id_eq
-- name    : FD1D.V5.Transport.stateDyadicMass_cdf_sub_id_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:15:11.075561+00:00
-- url     : https://prove2.me/theorems/cf61ed84-e480-56b9-9b3f-0d87af6dc91f
-- title:
--   Transport: state Dyadic Mass cdf sub id eq
-- statement:
--   The Transport construction uses the state Dyadic Mass cdf sub id eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L349-L362
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L349-L362

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.stateDyadicMass_cdf_sub_id_eq
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stateDyadicMass a x).piecewiseCDF z - z =
      haarCombination (haarNodeLeft (L := L))
        (haarNodeWidth (L := L))
        (stateHaarCoefficient a x) z := by sorry
