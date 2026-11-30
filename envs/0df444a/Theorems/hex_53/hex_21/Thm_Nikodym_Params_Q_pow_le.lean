-- Prove2me | Theorems.hex_53.hex_21.Thm_Nikodym_Params_Q_pow_le
-- name    : Nikodym.Params.Q_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:53:20.38505+00:00
-- url     : https://prove2.me/theorems/53210175-130e-5f47-93c9-bd32bc468354
-- title:
--   Params: Q pow le
-- statement:
--   Blueprint Q01: `Q i ^ (n * 2 ^ i) ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L119-L123
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L119-L123

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) (i : ℕ) : Q n q i ^ (n * 2 ^ i) ≤ q := by sorry
