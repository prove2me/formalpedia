-- Prove2me | Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
-- name    : Nikodym.Scaffold.neg_mem_box_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:45:54.797729+00:00
-- url     : https://prove2.me/theorems/6f1bcf12-11d5-50b0-964e-e1dd74a1a808
-- title:
--   Scaffold: neg mem box iff
-- statement:
--   Blueprint S03: boxes are closed under negation (iff form).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L110-L111
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L110-L111

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.neg_mem_box_iff {x : R} {T : ℝ} : -x ∈ box σ T ↔ x ∈ box σ T := by sorry
