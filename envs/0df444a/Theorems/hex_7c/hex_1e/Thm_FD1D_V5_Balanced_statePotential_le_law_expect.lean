-- Prove2me | Theorems.hex_7c.hex_1e.Thm_FD1D_V5_Balanced_statePotential_le_law_expect
-- name    : FD1D.V5.Balanced.statePotential_le_law_expect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:48:41.898056+00:00
-- url     : https://prove2.me/theorems/7c1e6da7-2b7a-5796-a3fc-ebd74f757fa7
-- title:
--   Balanced: state Potential le law expect
-- statement:
--   Every state potential is bounded by the maximizer law's expectation.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L213-L243
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L213-L243

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.statePotential_le_law_expect
    (L m : ℕ) (a : ℝ)
    (x : InventoryState (DyadicNode L) m) :
    Dynamics.statePotential a x ≤
      (law L m a).expect (Dynamics.statePotential a) := by sorry
