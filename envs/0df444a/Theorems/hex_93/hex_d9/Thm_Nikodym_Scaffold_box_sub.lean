-- Prove2me | Theorems.hex_93.hex_d9.Thm_Nikodym_Scaffold_box_sub
-- name    : Nikodym.Scaffold.box_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:25.937673+00:00
-- url     : https://prove2.me/theorems/93d9b79e-9ea7-46f5-9005-c61a2456b3d1
-- title:
--   Scaffold: box sub
-- statement:
--   Blueprint S03: `box S - box T ⊆ box (S + T)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L119-L121
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L119-L121

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.box_sub {x y : R} {S T : ℝ} (hx : x ∈ box σ S) (hy : y ∈ box σ T) :
    x - y ∈ box σ (S + T) := by sorry
