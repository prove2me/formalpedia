-- Prove2me | Theorems.hex_d5.hex_b5.Thm_Komlos_exists_sign_mul_add_eq
-- name    : Komlos.exists_sign_mul_add_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:00:51.836861+00:00
-- url     : https://prove2.me/theorems/d5b544a5-a870-57fb-89a3-834f0ff68206
-- title:
--   Komlos: exists sign mul add eq
-- statement:
--   If `β ≥ 1 / 3` and `|a| ≤ 1 - β`, some `c ∈ [-1, 1]` satisfies `c * β + a = ±1 / 3`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L31-L41
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L31-L41

module
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Definitions.hex_d5.hex_32.Def_Komlos_Pullback
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem Komlos.exists_sign_mul_add_eq {β a : ℝ} (hβ : 3⁻¹ ≤ β) (ha : |a| ≤ 1 - β) :
    ∃ e c : ℝ, (e = 1 ∨ e = -1) ∧ |c| ≤ 1 ∧ c * β + a = e / 3 := by sorry
