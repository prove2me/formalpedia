-- Prove2me | Theorems.hex_4a.hex_65.Thm_Auto_integral_mul_conj_eq_zero_of_disjoint
-- name    : Auto.integral_mul_conj_eq_zero_of_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:34:43.541474+00:00
-- url     : https://prove2.me/theorems/4a6540b9-8e59-5aa4-a13b-5195b3fc281b
-- title:
--   Auto: integral mul conj eq zero of disjoint
-- statement:
--   **Plancherel plus disjoint Fourier supports** forces the pairing to vanish.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L491-L510
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L491-L510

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
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Auto.integral_mul_conj_eq_zero_of_disjoint (u v : 𝓢(V, ℂ))
    (hdisj : Disjoint (Function.support fun ξ : V ↦ (𝓕 u) ξ)
      (Function.support fun ξ : V ↦ (𝓕 v) ξ)) :
    ∫ x, u x * (starRingEnd ℂ) (v x) = 0 := by sorry
