-- Prove2me | Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
-- name    : Nikodym.Scaffold.coe_boxFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:48:09.4552+00:00
-- url     : https://prove2.me/theorems/615bc28f-f11b-558c-a636-7f27788eec27
-- title:
--   Scaffold: coe box Finset
-- statement:
--   Blueprint S03: `boxFinset` coerces to `box`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L340-L342
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L340-L342

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.coe_boxFinset (h : Scaffold b σ φ K₀ K₁) (T : ℝ) :
    (h.boxFinset T : Set R) = box σ T := by sorry
