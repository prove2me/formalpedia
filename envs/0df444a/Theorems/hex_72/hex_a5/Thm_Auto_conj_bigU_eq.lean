-- Prove2me | Theorems.hex_72.hex_a5.Thm_Auto_conj_bigU_eq
-- name    : Auto.conj_bigU_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:51:23.184489+00:00
-- url     : https://prove2.me/theorems/72a5d1a3-c99d-5c93-9f24-393b12b18f04
-- title:
--   Auto: conj big U eq
-- statement:
--   The conjugate of `U_s`, expanded.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1232-L1240
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1232-L1240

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
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
omit [MeasurableSpace α]

theorem Auto.conj_bigU_eq (f : Fin M → α → ℂ) (s : ℕ) (x : α) :
    conj (bigU f s x)
      = ∑ a : Fin M, ∑ b : Fin M,
          (psi (((2:ℝ)⁻¹) ^ s * ((b : ℤ) - (a : ℤ))) : ℂ) * (conj (f a x) * f b x) := by sorry
