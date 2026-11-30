-- Prove2me | Theorems.hex_bc.hex_48.Thm_Auto_sum_bigU_eq_bigUfull
-- name    : Auto.sum_bigU_eq_bigUfull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:37.928871+00:00
-- url     : https://prove2.me/theorems/bc48848c-c08e-54e8-9465-b674fb0745aa
-- title:
--   Auto: sum big U eq big Ufull
-- statement:
--   **(4.1) in operator form**: the dyadic pieces `U_s`, `0 ≤ s < L`, add up to `U`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1606-L1646
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1606-L1646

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

theorem Auto.sum_bigU_eq_bigUfull {M : ℕ} (f : Fin M → α → ℂ) {n : ℕ}
    (hMn : (M : ℝ) ≤ 2 ^ n) (x : α) :
    ∑ s ∈ Finset.range (n + 1), bigU f s x = bigUfull f x := by sorry
