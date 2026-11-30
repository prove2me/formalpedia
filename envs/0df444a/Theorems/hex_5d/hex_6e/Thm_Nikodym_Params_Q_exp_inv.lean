-- Prove2me | Theorems.hex_5d.hex_6e.Thm_Nikodym_Params_Q_exp_inv
-- name    : Nikodym.Params.Q_exp_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:15.128052+00:00
-- url     : https://prove2.me/theorems/5d6e689c-75ae-4657-b73c-510d1e4c90a4
-- title:
--   Params: Q exp inv
-- statement:
--   The exponent in `Q` agrees with the reciprocal of the natural number `n * 2^i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L50-L53
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L50-L53

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_exp_inv (n i : ℕ) :
    1 / ((n : ℝ) * 2 ^ i) = ((n * 2 ^ i : ℕ) : ℝ)⁻¹ := by sorry
