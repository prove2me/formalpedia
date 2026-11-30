-- Prove2me | Theorems.hex_8d.hex_09.Thm_FD1D_refreshAssignment_preserves_later
-- name    : FD1D.refreshAssignment_preserves_later
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:40.982281+00:00
-- url     : https://prove2.me/theorems/8d09e2b0-fa54-5ed8-8d63-014b7e673ea5
-- title:
--   FD1 D: refresh Assignment preserves later
-- statement:
--   Advancing step `k` also leaves every label strictly above `k` alone.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L82-L88
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L82-L88

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_preserves_later {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : k < j.val) :
    refreshAssignment initial replenishment (k + 1) j =
      refreshAssignment initial replenishment k j := by sorry
