-- Prove2me | Theorems.hex_4f.hex_8e.Thm_Auto_bigU_eq_integral
-- name    : Auto.bigU_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:14.532646+00:00
-- url     : https://prove2.me/theorems/4f8e2384-ea94-56a7-aec5-97ec49f9e444
-- title:
--   Auto: big U eq integral
-- statement:
--   **Identity (4.2)**: `U_s = ∫₀¹ K_s(θ) i V(θ) dθ`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1161-L1222
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1161-L1222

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
omit [MeasurableSpace α]

theorem Auto.bigU_eq_integral {M : ℕ} (f : Fin M → α → ℂ) (s : ℕ) (x : α) :
    bigU f s x
      = ∫ θ in (0:ℝ)..1, Kker s θ * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) := by sorry
