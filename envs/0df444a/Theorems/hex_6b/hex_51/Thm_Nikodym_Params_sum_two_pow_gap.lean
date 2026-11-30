-- Prove2me | Theorems.hex_6b.hex_51.Thm_Nikodym_Params_sum_two_pow_gap
-- name    : Nikodym.Params.sum_two_pow_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:45.882205+00:00
-- url     : https://prove2.me/theorems/6b51507f-d7ce-5d90-8df8-3d9fa64dd7d6
-- title:
--   Params: sum two pow gap
-- statement:
--   Geometric sum of successive powers of two: `∑_{1 ≤ j < i} 2^{i-j} = 2^i - 2`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L89-L100
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L89-L100

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.sum_two_pow_gap {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - j) = 2 ^ i - 2 := by sorry
