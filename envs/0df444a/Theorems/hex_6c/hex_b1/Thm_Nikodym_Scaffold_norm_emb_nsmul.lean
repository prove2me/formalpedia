-- Prove2me | Theorems.hex_6c.hex_b1.Thm_Nikodym_Scaffold_norm_emb_nsmul
-- name    : Nikodym.Scaffold.norm_emb_nsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:20.255362+00:00
-- url     : https://prove2.me/theorems/6cb131da-d4c6-594d-b55b-74caeec00c03
-- title:
--   Scaffold: norm emb nsmul
-- statement:
--   Blueprint S02: `‖emb σ (n • x)‖ = n * ‖emb σ x‖` for `n : ℕ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L237-L238
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L237-L238

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.norm_emb_nsmul (n : ℕ) (x : R) : ‖emb σ (n • x)‖ = n * ‖emb σ x‖ := by sorry
