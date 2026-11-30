-- Prove2me | Theorems.hex_a7.hex_a6.Thm_Nikodym_Params_D_sq_le_rpow
-- name    : Nikodym.Params.D_sq_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.844078+00:00
-- url     : https://prove2.me/theorems/a7a6ca5c-96d7-49d4-8e1a-d0d16f83f229
-- title:
--   Params: D sq le rpow
-- statement:
--   Blueprint Q01: `(D (i+1) : ℝ) ^ 2 ≤ q^{2(1 - 2^{-i})/n}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L261-L286
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L261-L286

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_sq_le_rpow (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (1 - (2 : ℝ)⁻¹ ^ i) / n) := by sorry
