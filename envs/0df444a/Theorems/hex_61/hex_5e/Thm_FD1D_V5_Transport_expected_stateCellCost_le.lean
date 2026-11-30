-- Prove2me | Theorems.hex_61.hex_5e.Thm_FD1D_V5_Transport_expected_stateCellCost_le
-- name    : FD1D.V5.Transport.expected_stateCellCost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:30:23.540805+00:00
-- url     : https://prove2.me/theorems/615e398b-769d-5b1b-a13e-0b0bd231471d
-- title:
--   Transport: expected state Cell Cost le
-- statement:
--   The Transport construction uses the expected state Cell Cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L573-L611
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Transport.lean#L573-L611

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

theorem FD1D.V5.Transport.expected_stateCellCost_le
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v)) :
    μ.expect (stateCellCost a ha hm) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        Real.sqrt ((1 / 12) *
          μ.expect (Dynamics.stateTransportEnergy a)) := by sorry
