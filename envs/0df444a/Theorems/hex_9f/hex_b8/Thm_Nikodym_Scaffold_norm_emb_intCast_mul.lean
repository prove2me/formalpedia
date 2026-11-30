-- Prove2me | Theorems.hex_9f.hex_b8.Thm_Nikodym_Scaffold_norm_emb_intCast_mul
-- name    : Nikodym.Scaffold.norm_emb_intCast_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:46.353252+00:00
-- url     : https://prove2.me/theorems/9fb8f777-b064-5b7d-90bd-a99e99f3c7cb
-- title:
--   Scaffold: norm emb int Cast mul
-- statement:
--   Blueprint S02: `‖emb σ ((z : R) * x)‖ = |z| * ‖emb σ x‖` for `z : ℤ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L241-L242
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L241-L242

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.norm_emb_intCast_mul (z : ℤ) (x : R) : ‖emb σ ((z : R) * x)‖ = |z| * ‖emb σ x‖ := by sorry
