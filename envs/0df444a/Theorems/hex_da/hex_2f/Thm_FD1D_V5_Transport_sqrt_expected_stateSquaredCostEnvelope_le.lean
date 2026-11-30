-- Prove2me | Theorems.hex_da.hex_2f.Thm_FD1D_V5_Transport_sqrt_expected_stateSquaredCostEnvelope_le
-- name    : FD1D.V5.Transport.sqrt_expected_stateSquaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:42:35.866353+00:00
-- url     : https://prove2.me/theorems/da2f7a81-97e1-4743-83dd-71dde0f21d97
-- title:
--   Transport: sqrt expected state Squared Cost Envelope le
-- statement:
--   The count-law RMS envelope.  Tree symmetry converts its mean Haar energy to
--   `E[G]/12`, yielding exactly the transport-cost inequality in the manuscript.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L286-L314
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean#L286-L314

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}

theorem FD1D.V5.Transport.sqrt_expected_stateSquaredCostEnvelope_le
    (a : ℝ)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    Real.sqrt (μ.expect (stateSquaredCostEnvelope a)) ≤
      dyadicCellWidth L +
        Real.sqrt ((1 / 12) *
          μ.expect (Dynamics.stateTransportEnergy a)) := by sorry
