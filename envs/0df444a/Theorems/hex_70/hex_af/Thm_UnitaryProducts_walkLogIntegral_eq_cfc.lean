-- Prove2me | Theorems.hex_70.hex_af.Thm_UnitaryProducts_walkLogIntegral_eq_cfc
-- name    : UnitaryProducts.walkLogIntegral_eq_cfc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:20.953189+00:00
-- url     : https://prove2.me/theorems/70afae44-5223-5ea4-8df4-04fa67c1d3e7
-- title:
--   Unitary Products: walk Log Integral eq cfc
-- statement:
--   The scalar logarithm integral passes through the functional calculus.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L371-L410
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L371-L410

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
open MeasureTheory Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.walkLogIntegral_eq_cfc (V : 𝕄) [IsStarNormal V]
    (hspec : spectrum ℂ V ⊆ Complex.slitPlane) :
    walkLogIntegral V = cfc Complex.log V := by sorry
