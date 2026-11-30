-- Prove2me | Theorems.hex_4d.hex_37.Thm_FD1D_refreshAssignment_current_is_original
-- name    : FD1D.refreshAssignment_current_is_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:50.225751+00:00
-- url     : https://prove2.me/theorems/4d37eb77-50fd-49db-a160-b616a4731143
-- title:
--   FD1 D: refresh Assignment current is original
-- statement:
--   Immediately before step `k`, label `k` still denotes original supply.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L56-L60
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L56-L60

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_current_is_original {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (hk : k < m) :
    refreshAssignment initial replenishment k ⟨k, hk⟩ =
      initial ⟨k, hk⟩ := by sorry
