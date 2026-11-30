-- Prove2me | Theorems.hex_6a.hex_d1.Thm_Nikodym_Scaffold_emb_sub
-- name    : Nikodym.Scaffold.emb_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:11.847663+00:00
-- url     : https://prove2.me/theorems/6ad1258e-ac9f-5e71-88cd-0c823614ee2a
-- title:
--   Scaffold: emb sub
-- statement:
--   Blueprint S02: `emb` respects subtraction.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L81-L81
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L81-L81

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_sub (x y : R) : emb σ (x - y) = emb σ x - emb σ y := by sorry
