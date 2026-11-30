-- Prove2me | Theorems.hex_53.hex_20.Thm_Nikodym_Scaffold_nsmul_mem_box
-- name    : Nikodym.Scaffold.nsmul_mem_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:20:43.251167+00:00
-- url     : https://prove2.me/theorems/5320fc15-fcdf-5686-ba0a-dd316e8410ca
-- title:
--   Scaffold: nsmul mem box
-- statement:
--   Blueprint S03: `n • box T ⊆ box (n * T)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L153-L154
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L153-L154

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.nsmul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) : n • x ∈ box σ (n * T) := by sorry
