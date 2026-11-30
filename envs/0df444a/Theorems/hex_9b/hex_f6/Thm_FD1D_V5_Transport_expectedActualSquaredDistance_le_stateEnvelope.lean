-- Prove2me | Theorems.hex_9b.hex_f6.Thm_FD1D_V5_Transport_expectedActualSquaredDistance_le_stateEnvelope
-- name    : FD1D.V5.Transport.expectedActualSquaredDistance_le_stateEnvelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:36:10.412203+00:00
-- url     : https://prove2.me/theorems/9bf69e62-fdbc-5b30-806a-87bda24eeacb
-- title:
--   Transport: expected Actual Squared Distance le state Envelope
-- statement:
--   The Transport construction uses the expected Actual Squared Distance le state Envelope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L205-L228
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L205-L228

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.expectedActualSquaredDistance_le_stateEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m) (fallback : Fin m) :
    expectedActualSquaredDistance C
        (stateDyadicMass a C.countState) fallback ≤
      stateSquaredCostEnvelope a C.countState := by sorry
