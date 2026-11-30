-- Prove2me | Theorems.hex_c2.hex_f4.Thm_FD1D_V5_Transport_stationary_expected_haarL2_eq_transportEnergy
-- name    : FD1D.V5.Transport.stationary_expected_haarL2_eq_transportEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:29:51.738174+00:00
-- url     : https://prove2.me/theorems/c2f4da8d-f634-4fba-8ab0-fa84e8061d15
-- title:
--   Transport: stationary expected haar L2 eq transport Energy
-- statement:
--   The Transport construction uses the stationary expected haar L2 eq transport Energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L524-L535
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L524-L535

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

theorem FD1D.V5.Transport.stationary_expected_haarL2_eq_transportEnergy
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (Dynamics.kernel a ha hm).IsStationary μ) :
    μ.expect (fun x =>
        haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
          (stateHaarCoefficient a x)) =
      (1 / 12) * μ.expect (Dynamics.stateTransportEnergy a) := by sorry
