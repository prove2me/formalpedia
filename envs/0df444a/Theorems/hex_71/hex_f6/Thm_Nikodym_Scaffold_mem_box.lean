-- Prove2me | Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
-- name    : Nikodym.Scaffold.mem_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:43:30.209118+00:00
-- url     : https://prove2.me/theorems/71f6c729-582f-5c39-99a7-88582a5aa1c6
-- title:
--   Scaffold: mem box
-- statement:
--   Blueprint S01: membership in a box.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L72-L72
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L72-L72

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.mem_box {x : R} {T : ℝ} : x ∈ box σ T ↔ ∀ i, |σ i x| ≤ T := by sorry
