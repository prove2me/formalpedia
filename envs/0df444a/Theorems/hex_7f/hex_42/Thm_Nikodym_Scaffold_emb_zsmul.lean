-- Prove2me | Theorems.hex_7f.hex_42.Thm_Nikodym_Scaffold_emb_zsmul
-- name    : Nikodym.Scaffold.emb_zsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:02.53116+00:00
-- url     : https://prove2.me/theorems/7f42044f-da1e-598f-998c-48c712cf9f95
-- title:
--   Scaffold: emb zsmul
-- statement:
--   Blueprint S02: `emb` is `ℤ`-linear.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L90-L90
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L90-L90

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_zsmul (z : ℤ) (x : R) : emb σ (z • x) = z • emb σ x := by sorry
