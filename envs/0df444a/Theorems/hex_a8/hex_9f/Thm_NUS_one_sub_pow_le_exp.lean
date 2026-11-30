-- Prove2me | Theorems.hex_a8.hex_9f.Thm_NUS_one_sub_pow_le_exp
-- name    : NUS.one_sub_pow_le_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:48:33.080894+00:00
-- url     : https://prove2.me/theorems/a89fd270-f55e-407a-8b6c-d22e4d431bf2
-- title:
--   NUS: one sub pow le exp
-- statement:
--   `(1-θ)^n ≤ exp (-θ n)`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L438-L446
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L438-L446

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.one_sub_pow_le_exp {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (1 - θ) ^ n ≤ Real.exp (-(θ * n)) := by sorry
