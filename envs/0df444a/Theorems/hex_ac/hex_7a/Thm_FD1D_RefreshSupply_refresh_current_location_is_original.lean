-- Prove2me | Theorems.hex_ac.hex_7a.Thm_FD1D_RefreshSupply_refresh_current_location_is_original
-- name    : FD1D.RefreshSupply.refresh_current_location_is_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:59:27.056151+00:00
-- url     : https://prove2.me/theorems/ac7a54f8-6613-5258-ad10-ca7adc537a34
-- title:
--   Refresh Supply: refresh current location is original
-- statement:
--   At step `k`, the scheduled match removes original label `k`, not any label
--   that was replenished at an earlier step.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L211-L216
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L211-L216

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply

theorem FD1D.RefreshSupply.refresh_current_location_is_original {L m k : ℕ}
    (initial replenishment : RefreshSupply L m) (hk : k < m) :
    (initial.refresh replenishment k).location ⟨k, hk⟩ =
      initial.location ⟨k, hk⟩ := by sorry
