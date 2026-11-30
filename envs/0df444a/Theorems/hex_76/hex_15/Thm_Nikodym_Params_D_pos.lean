-- Prove2me | Theorems.hex_76.hex_15.Thm_Nikodym_Params_D_pos
-- name    : Nikodym.Params.D_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:40:13.696477+00:00
-- url     : https://prove2.me/theorems/7615279a-8ad6-5c81-8862-6e9826b685d4
-- title:
--   Params: D pos
-- statement:
--   Blueprint Q01: `D i ≥ 1` for `q ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L141-L142
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L141-L142

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_pos (hq : 1 ≤ q) (i : ℕ) : 1 ≤ D n q i := by sorry
