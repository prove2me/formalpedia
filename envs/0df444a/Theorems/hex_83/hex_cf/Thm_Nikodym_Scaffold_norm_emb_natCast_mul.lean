-- Prove2me | Theorems.hex_83.hex_cf.Thm_Nikodym_Scaffold_norm_emb_natCast_mul
-- name    : Nikodym.Scaffold.norm_emb_natCast_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:23:01.940324+00:00
-- url     : https://prove2.me/theorems/83cf8125-6e88-5625-99bc-7f2cf70dac55
-- title:
--   Scaffold: norm emb nat Cast mul
-- statement:
--   Blueprint S02: `‖emb σ ((n : R) * x)‖ = n * ‖emb σ x‖` for `n : ℕ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L245-L246
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L245-L246

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.norm_emb_natCast_mul (n : ℕ) (x : R) : ‖emb σ ((n : R) * x)‖ = n * ‖emb σ x‖ := by sorry
