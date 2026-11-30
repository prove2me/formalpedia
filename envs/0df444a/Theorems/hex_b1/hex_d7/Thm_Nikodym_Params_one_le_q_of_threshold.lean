-- Prove2me | Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
-- name    : Nikodym.Params.one_le_q_of_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:01:20.734692+00:00
-- url     : https://prove2.me/theorems/b1d79a30-6405-4b5c-817c-2e566f2c4d69
-- title:
--   Params: one le q of threshold
-- statement:
--   The threshold forces `1 ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L319-L320
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L319-L320

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.one_le_q_of_threshold {h : ℕ} (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) : 1 ≤ q := by sorry
