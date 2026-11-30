-- Prove2me | Theorems.hex_4f.hex_cd.Thm_SoficGroups_KunThomFiberCoarea_natDist_zero_indicator_le
-- name    : SoficGroups.KunThomFiberCoarea.natDist_zero_indicator_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:23.501339+00:00
-- url     : https://prove2.me/theorems/4fcdc8f8-8880-42a0-92d9-7569ecab11ab
-- title:
--   SoficGroups.KunThomFiberCoarea.natDist_zero_indicator_le
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomFiberCoarea

theorem SoficGroups.KunThomFiberCoarea.natDist_zero_indicator_le (a b : ℕ) :
    Nat.dist (if a = 0 then 1 else 0)
      (if b = 0 then 1 else 0) ≤ Nat.dist a b := by sorry
