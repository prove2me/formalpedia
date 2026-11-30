-- Prove2me | Theorems.hex_c2.hex_a6.Thm_Nikodym_Scaffold_emb_nsmul
-- name    : Nikodym.Scaffold.emb_nsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:06.4959+00:00
-- url     : https://prove2.me/theorems/c2a6ecdb-43f2-5e36-81b6-6d5797e3cb7e
-- title:
--   Scaffold: emb nsmul
-- statement:
--   Blueprint S02: `emb` respects `ℕ`-scalars.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L93-L93
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L93-L93

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.emb_nsmul (n : ℕ) (x : R) : emb σ (n • x) = n • emb σ x := by sorry
