-- Prove2me | Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
-- name    : Nikodym.Scaffold.mem_boxFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:46:05.428253+00:00
-- url     : https://prove2.me/theorems/79b86c4d-e9a3-530f-9108-b5b458dba435
-- title:
--   Scaffold: mem box Finset
-- statement:
--   Blueprint S03: membership in `boxFinset`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L335-L337
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L335-L337

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.mem_boxFinset (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R} :
    x ∈ h.boxFinset T ↔ ∀ i, |σ i x| ≤ T := by sorry
