-- Prove2me | Theorems.hex_78.hex_6a.Thm_Auto_integral_Kker_mul_eZ
-- name    : Auto.integral_Kker_mul_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:03.14707+00:00
-- url     : https://prove2.me/theorems/786aa33b-1972-5a25-bf6b-d96362e3e2bb
-- title:
--   Auto: integral Kker mul e Z
-- statement:
--   **Orthogonality of the kernel**: `∫₀¹ K_s(θ) e(mθ) dθ = ψ(2^{-s}(-m))`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1085-L1112
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1085-L1112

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
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.integral_Kker_mul_eZ (s : ℕ) (m : ℤ) :
    (∫ θ in (0:ℝ)..1, Kker s θ * eZ m θ) = (psi (((2:ℝ)⁻¹) ^ s * (-m : ℤ)) : ℂ) := by sorry
