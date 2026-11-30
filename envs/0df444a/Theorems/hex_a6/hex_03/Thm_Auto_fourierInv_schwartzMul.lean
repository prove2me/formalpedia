-- Prove2me | Theorems.hex_a6.hex_03.Thm_Auto_fourierInv_schwartzMul
-- name    : Auto.fourierInv_schwartzMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:31:13.685572+00:00
-- url     : https://prove2.me/theorems/a603feb8-4ac4-4bf3-b54c-b6866f039eba
-- title:
--   Auto: fourier Inv schwartz Mul
-- statement:
--   **Multiplication-convolution duality**: the inverse Fourier transform of a product is
--   the convolution of the inverse transforms.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L437-L444
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L437-L444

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

theorem Auto.fourierInv_schwartzMul (a b : 𝓢(V, ℂ)) :
    𝓕⁻ (schwartzMul a b)
      = SchwartzMap.convolution (mul ℂ ℂ) (𝓕⁻ a) (𝓕⁻ b) := by sorry
