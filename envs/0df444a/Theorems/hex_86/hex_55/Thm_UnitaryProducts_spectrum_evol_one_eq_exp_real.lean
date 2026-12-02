-- Prove2me | Theorems.hex_86.hex_55.Thm_UnitaryProducts_spectrum_evol_one_eq_exp_real
-- name    : UnitaryProducts.spectrum_evol_one_eq_exp_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:30.777621+00:00
-- url     : https://prove2.me/theorems/86558cbd-2e40-5edc-8188-ca7274531392
-- title:
--   Unitary Products: spectrum evol one eq exp real
-- statement:
--   Every eigenvalue of $e^{-iH}$ is $e^{-iu}$ with $|u| \le \|H\|$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L423-L434
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L423-L434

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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.spectrum_evol_one_eq_exp_real {H : 𝕄} (hH : H.IsHermitian)
    {z : ℂ} (hz : z ∈ spectrum ℂ (evol H 1)) :
    ∃ u : ℝ, |u| ≤ ‖H‖ ∧ z = Complex.exp (-I * (u : ℂ)) := by sorry
