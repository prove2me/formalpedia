-- Prove2me | Theorems.hex_c3.hex_1d.Thm_FD1D_RefreshSupply_refresh_countState_at_card
-- name    : FD1D.RefreshSupply.refresh_countState_at_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:30:13.880711+00:00
-- url     : https://prove2.me/theorems/c31d19d4-d9ce-574b-b68a-627581929f3d
-- title:
--   Refresh Supply: refresh count State at card
-- statement:
--   For every replenishment outcome, the terminal count state is exactly the
--   fiber-count state of that outcome.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L200-L205
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L200-L205

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply

theorem FD1D.RefreshSupply.refresh_countState_at_card {L m : ℕ}
    (initial : RefreshSupply L m) (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m) :
    (initial.refresh (R.supply ω) m).countState =
      assignmentState ω := by sorry
