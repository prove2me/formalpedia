-- Prove2me | Theorems.hex_53.hex_10.Thm_Nikodym_Params_prod_Q_pow_ge
-- name    : Nikodym.Params.prod_Q_pow_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:30:25.739123+00:00
-- url     : https://prove2.me/theorems/53102601-e853-562d-b45e-13b825ee515b
-- title:
--   Params: prod Q pow ge
-- statement:
--   Blueprint Q02: product lower bound on the `Q i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L404-L455
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L404-L455

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.prod_Q_pow_ge {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (∏ i ∈ Ico 1 h, ((Q n q i : ℝ)) ^ n) ≥
      2 ^ (-(n : ℝ) * (h - 1)) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) := by sorry
