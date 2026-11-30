-- Prove2me | Theorems.hex_c8.hex_f2.Thm_FD1D_V5_Transport_sqrt_average_stateSquaredCostEnvelope_le
-- name    : FD1D.V5.Transport.sqrt_average_stateSquaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:24.286084+00:00
-- url     : https://prove2.me/theorems/c8f2abcf-57de-515b-a25f-8f116e2a627c
-- title:
--   Transport: sqrt average state Squared Cost Envelope le
-- statement:
--   RMS transport for a uniform mixture of finite count laws.  Each law may be
--   different, but each must retain the child-subtree swap symmetries.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L29-L96
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L29-L96

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}
open FD1D.V5.Transport

theorem FD1D.V5.Transport.sqrt_average_stateSquaredCostEnvelope_le
    (a : ℝ) (mu : ℕ → FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T)
    (hinv : ∀ t (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant (mu t)
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
            (mu t).expect (stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L +
        Real.sqrt
          ((1 / 12) *
            ((∑ t ∈ Finset.range T,
              (mu t).expect (Dynamics.stateTransportEnergy a)) /
                (T : ℝ))) := by sorry
