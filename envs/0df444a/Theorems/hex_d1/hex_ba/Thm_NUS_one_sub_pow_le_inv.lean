-- Prove2me | Theorems.hex_d1.hex_ba.Thm_NUS_one_sub_pow_le_inv
-- name    : NUS.one_sub_pow_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:46:05.341549+00:00
-- url     : https://prove2.me/theorems/d1ba5158-269a-4c2e-9408-bb7f33dfcaed
-- title:
--   NUS: one sub pow le inv
-- statement:
--   For `0 ≤ θ ≤ 1` we have `(1-θ)^d ≤ 1/(1+θd)`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L401-L414
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L401-L414

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.one_sub_pow_le_inv {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (1 - θ) ^ d ≤ 1 / (1 + θ * d) := by sorry
