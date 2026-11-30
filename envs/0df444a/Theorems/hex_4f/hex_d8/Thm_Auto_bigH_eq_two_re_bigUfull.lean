-- Prove2me | Theorems.hex_4f.hex_d8.Thm_Auto_bigH_eq_two_re_bigUfull
-- name    : Auto.bigH_eq_two_re_bigUfull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:42.160133+00:00
-- url     : https://prove2.me/theorems/4fd8ad41-380f-5c5d-b33b-1435d9ac6a12
-- title:
--   Auto: big H eq two re big Ufull
-- statement:
--   `H = 2 Re U`: the off-diagonal part of `|∑ f_j|²`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1649-L1678
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1649-L1678

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.bigH_eq_two_re_bigUfull {M : ℕ} (f : Fin M → α → ℂ) (x : α) :
    bigH f x = 2 * (bigUfull f x).re := by sorry
