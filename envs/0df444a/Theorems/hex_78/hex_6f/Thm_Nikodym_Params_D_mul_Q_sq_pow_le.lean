-- Prove2me | Theorems.hex_78.hex_6f.Thm_Nikodym_Params_D_mul_Q_sq_pow_le
-- name    : Nikodym.Params.D_mul_Q_sq_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:22.253715+00:00
-- url     : https://prove2.me/theorems/786fc32e-be86-4f8e-a770-120a3f60078e
-- title:
--   Params: D mul Q sq pow le
-- statement:
--   Blueprint Q01: `(D i * Q i ^ 2) ^ n ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L192-L197
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L192-L197

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_mul_Q_sq_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    (D n q i * Q n q i ^ 2) ^ n ≤ q := by sorry
