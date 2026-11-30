-- Prove2me | Theorems.hex_56.hex_ac.Thm_Nikodym_Params_D_mono
-- name    : Nikodym.Params.D_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:54.542073+00:00
-- url     : https://prove2.me/theorems/56aca177-76c3-5777-a0e5-9e1ce964ea09
-- title:
--   Params: D mono
-- statement:
--   Blueprint Q01: `D` is monotone in the index.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L145-L148
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L145-L148

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_mono (hq : 1 ≤ q) {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) : D n q j ≤ D n q i := by sorry
