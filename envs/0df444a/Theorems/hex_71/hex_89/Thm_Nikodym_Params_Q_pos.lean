-- Prove2me | Theorems.hex_71.hex_89.Thm_Nikodym_Params_Q_pos
-- name    : Nikodym.Params.Q_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:39:27.93366+00:00
-- url     : https://prove2.me/theorems/71896f14-f6ea-5769-b8b7-565a895e1b46
-- title:
--   Params: Q pos
-- statement:
--   Blueprint Q01: `Q i ≥ 1` for `q ≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L126-L128
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L126-L128

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_pos (hq : 1 ≤ q) (i : ℕ) : 1 ≤ Q n q i := by sorry
