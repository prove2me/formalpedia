-- Prove2me | Theorems.hex_71.hex_49.Thm_Nikodym_Params_prod_D_sq_le
-- name    : Nikodym.Params.prod_D_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:34:06.857363+00:00
-- url     : https://prove2.me/theorems/7149b088-6298-53eb-b252-2480524c2177
-- title:
--   Params: prod D sq le
-- statement:
--   Blueprint Q02: product upper bound on the `D_{i+1}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L458-L480
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L458-L480

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.prod_D_sq_le {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    ∏ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (h - 1) / (n : ℝ)) := by sorry
