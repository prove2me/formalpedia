-- Prove2me | Theorems.hex_a8.hex_77.Thm_Nikodym_Params_sum_inv_two_pow
-- name    : Nikodym.Params.sum_inv_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:14.770713+00:00
-- url     : https://prove2.me/theorems/a87711d6-2118-5742-b42b-7ce9c27aa524
-- title:
--   Params: sum inv two pow
-- statement:
--   Blueprint Q02: the geometric sum `∑_{i=1}^{h-1} 2^{-i} = 1 - 2^{1-h}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L302-L316
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L302-L316

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.sum_inv_two_pow {h : ℕ} (hh : 1 ≤ h) :
    ∑ i ∈ Ico 1 h, ((2 : ℝ)⁻¹) ^ i = 1 - (2⁻¹) ^ (h - 1) := by sorry
