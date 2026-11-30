-- Prove2me | Theorems.hex_61.hex_cc.Thm_Nikodym_Params_D_sq_exp
-- name    : Nikodym.Params.D_sq_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:30:11.904437+00:00
-- url     : https://prove2.me/theorems/61ccd613-7345-5e90-a2f2-55324cca0542
-- title:
--   Params: D sq exp
-- statement:
--   Exponent identity for the real form of `D_pow_le`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L242-L258
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L242-L258

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_sq_exp {i : ℕ} (hn : 1 ≤ n) :
    ((2 ^ i - 1 : ℕ) : ℝ) * 2 / ((n : ℝ) * 2 ^ i) =
      2 * (1 - (2 : ℝ)⁻¹ ^ i) / n := by sorry
