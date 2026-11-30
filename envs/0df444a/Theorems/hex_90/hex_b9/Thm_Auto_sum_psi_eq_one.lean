-- Prove2me | Theorems.hex_90.hex_b9.Thm_Auto_sum_psi_eq_one
-- name    : Auto.sum_psi_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:39:35.540993+00:00
-- url     : https://prove2.me/theorems/90b9f3ff-7bef-538f-a1c4-a5734e68604d
-- title:
--   Auto: sum psi eq one
-- statement:
--   **(4.1)**: the dyadic sums of the bump telescope to one.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L833-L862
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L833-L862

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

theorem Auto.sum_psi_eq_one {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : (k : ℝ) ≤ 2 ^ n) :
    ∑ s ∈ Finset.range (n + 1), psi (((2:ℝ)⁻¹) ^ s * k) = 1 := by sorry
