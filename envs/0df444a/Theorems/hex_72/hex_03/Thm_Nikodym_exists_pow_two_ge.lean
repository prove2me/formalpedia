-- Prove2me | Theorems.hex_72.hex_03.Thm_Nikodym_exists_pow_two_ge
-- name    : Nikodym.exists_pow_two_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:36.325779+00:00
-- url     : https://prove2.me/theorems/7203fc83-b58e-5736-b4a4-78c38e72128e
-- title:
--   Nikodym: exists pow two ge
-- statement:
--   Blueprint M01(a): there is `m` with `3h / 2^m ≤ ε/2`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L25-L32
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L25-L32

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.exists_pow_two_ge (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (3 * h : ℝ) / 2 ^ m ≤ ε / 2 := by sorry
