-- Prove2me | Theorems.hex_a2.hex_77.Thm_Nikodym_Params_le_M_of_pow_le
-- name    : Nikodym.Params.le_M_of_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:19:36.224321+00:00
-- url     : https://prove2.me/theorems/a277f5bc-03bc-5b70-976d-e41f3f0aee8b
-- title:
--   Params: le M of pow le
-- statement:
--   Blueprint Q01: an integer `a` with `a ^ n ≤ q` satisfies `a ≤ M n q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L69-L77
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L69-L77

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.le_M_of_pow_le {a : ℕ} (hn : 1 ≤ n) (h : a ^ n ≤ q) : a ≤ M n q := by sorry
