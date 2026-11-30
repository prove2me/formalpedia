-- Prove2me | Theorems.hex_cb.hex_07.Thm_Nikodym_Scaffold_zsmul_mem_box
-- name    : Nikodym.Scaffold.zsmul_mem_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:48:03.101301+00:00
-- url     : https://prove2.me/theorems/cb074a68-6a8c-5836-bd50-f020a51a7461
-- title:
--   Scaffold: zsmul mem box
-- statement:
--   Blueprint S03: `z • box T ⊆ box (|z| * T)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L143-L144
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L143-L144

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.zsmul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) : z • x ∈ box σ (|z| * T) := by sorry
