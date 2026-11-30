-- Prove2me | Theorems.hex_b6.hex_7b.Thm_Nikodym_Scaffold_emb_ne_zero
-- name    : Nikodym.Scaffold.emb_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:29.126613+00:00
-- url     : https://prove2.me/theorems/b67b8dfb-eff9-5236-a5bb-e4fdb96578e4
-- title:
--   Scaffold: emb ne zero
-- statement:
--   Blueprint S02: `emb σ x ≠ 0` for `x ≠ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L293-L294
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L293-L294

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.emb_ne_zero (h : Scaffold b σ φ K₀ K₁) {x : R} (hx : x ≠ 0) : emb σ x ≠ 0 := by sorry
