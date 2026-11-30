-- Prove2me | Theorems.hex_7e.hex_92.Thm_Nikodym_Scaffold_emb_zero
-- name    : Nikodym.Scaffold.emb_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:08.141759+00:00
-- url     : https://prove2.me/theorems/7e92d9b9-b993-4f23-9484-dd7de577b42e
-- title:
--   Scaffold: emb zero
-- statement:
--   Blueprint S02: `emb 0 = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L87-L87
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L87-L87

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_zero : emb σ (0 : R) = 0 := by sorry
