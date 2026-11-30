-- Prove2me | Theorems.hex_92.hex_db.Thm_Nikodym_Params_M_ge_half_rpow
-- name    : Nikodym.Params.M_ge_half_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:30:23.962384+00:00
-- url     : https://prove2.me/theorems/92db5c0a-5b3a-559f-a576-6b4239398a67
-- title:
--   Params: M ge half rpow
-- statement:
--   Blueprint Q02: `q^{1/n} / 2 ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L394-L397
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L394-L397

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.M_ge_half_rpow {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (q : ℝ) ^ (1 / (n : ℝ)) / 2 ≤ (M n q : ℝ) := by sorry
