-- Prove2me | Theorems.hex_62.hex_56.Thm_Nikodym_Params_sum_two_pow_pred
-- name    : Nikodym.Params.sum_two_pow_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:31.588722+00:00
-- url     : https://prove2.me/theorems/6256da7b-1204-47ab-8cb1-532307d9ae7a
-- title:
--   Params: sum two pow pred
-- statement:
--   Geometric sum of successive powers of two: `∑_{1 ≤ j < i} 2^{i-1-j} = 2^{i-1} - 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L80-L86
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L80-L86

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.sum_two_pow_pred {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Ico 1 i, 2 ^ (i - 1 - j) = 2 ^ (i - 1) - 1 := by sorry
