-- Prove2me | Theorems.hex_7f.hex_64.Thm_UnitaryProducts_norm_walkLogHessian_integrand_le
-- name    : UnitaryProducts.norm_walkLogHessian_integrand_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:05.415514+00:00
-- url     : https://prove2.me/theorems/7f64c16d-aa7a-5195-a732-a0de5fbd7e9f
-- title:
--   Unitary Products: norm walk Log Hessian integrand le
-- statement:
--   The norm estimate for the Hessian integrand retains two resolvent powers on
--   the acceleration and three on the squared velocity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L236-L253
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L236-L253

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [CompleteSpace A]

theorem UnitaryProducts.norm_walkLogHessian_integrand_le (Z D E : A) {t q : ℝ} (ht : 0 ≤ t) (hZ : ‖Z‖ ≤ q) :
    ‖Z * E * Z - (2 * t) • (Z * D * Z * D * Z)‖ ≤
      q ^ 2 * ‖E‖ + (2 * t) * q ^ 3 * ‖D‖ ^ 2 := by sorry
