-- Prove2me | Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
-- name    : UnitaryProducts.spectrum_evol_one_subset_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:47.021018+00:00
-- url     : https://prove2.me/theorems/c1052434-177e-575d-b4dd-5b87215beba1
-- title:
--   Unitary Products: spectrum evol one subset slit Plane
-- statement:
--   For $\|H\| < \pi$ the spectrum of $e^{-iH}$ lies in the slit plane.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L437-L445
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L437-L445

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

theorem UnitaryProducts.spectrum_evol_one_subset_slitPlane {H : 𝕄} (hH : H.IsHermitian)
    (hHn : ‖H‖ < π) : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane := by sorry
