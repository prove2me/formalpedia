-- Prove2me | Theorems.hex_c7.hex_11.Thm_Nikodym_Params_D_le_M
-- name    : Nikodym.Params.D_le_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:30:07.287137+00:00
-- url     : https://prove2.me/theorems/c711b75a-fe51-542d-a72d-a594bf014092
-- title:
--   Params: D le M
-- statement:
--   Blueprint Q01: `D i ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L238-L239
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L238-L239

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_le_M (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ≤ M n q := by sorry
