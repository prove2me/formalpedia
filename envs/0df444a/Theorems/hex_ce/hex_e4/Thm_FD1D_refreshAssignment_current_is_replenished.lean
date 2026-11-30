-- Prove2me | Theorems.hex_ce.hex_e4.Thm_FD1D_refreshAssignment_current_is_replenished
-- name    : FD1D.refreshAssignment_current_is_replenished
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:53:49.40394+00:00
-- url     : https://prove2.me/theorems/cee4aaa7-cb0b-4a96-9362-5a257fef0fc1
-- title:
--   FD1 D: refresh Assignment current is replenished
-- statement:
--   Immediately after step `k`, label `k` denotes its replenishment.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L63-L67
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L63-L67

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_current_is_replenished {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (hk : k < m) :
    refreshAssignment initial replenishment (k + 1) ⟨k, hk⟩ =
      replenishment ⟨k, hk⟩ := by sorry
