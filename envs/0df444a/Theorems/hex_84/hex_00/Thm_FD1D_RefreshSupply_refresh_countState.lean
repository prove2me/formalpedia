-- Prove2me | Theorems.hex_84.hex_00.Thm_FD1D_RefreshSupply_refresh_countState
-- name    : FD1D.RefreshSupply.refresh_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:27:26.85764+00:00
-- url     : https://prove2.me/theorems/8400a9c8-e199-4e52-a0c6-4ecd5368005c
-- title:
--   Refresh Supply: refresh count State
-- statement:
--   The Refresh Supply construction uses the refresh count State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L189-L193
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L189-L193

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply

theorem FD1D.RefreshSupply.refresh_countState {L m : ℕ}
    (initial replenishment : RefreshSupply L m) (k : ℕ) :
    (initial.refresh replenishment k).countState =
      refreshState initial.leaf replenishment.leaf k := by sorry

attribute [defeq] FD1D.RefreshSupply.refresh_countState
