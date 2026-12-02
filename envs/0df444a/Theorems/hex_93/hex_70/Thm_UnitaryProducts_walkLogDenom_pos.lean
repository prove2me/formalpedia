-- Prove2me | Theorems.hex_93.hex_70.Thm_UnitaryProducts_walkLogDenom_pos
-- name    : UnitaryProducts.walkLogDenom_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:34.890192+00:00
-- url     : https://prove2.me/theorems/93704594-1e8d-5e8d-935f-d9362fbe0026
-- title:
--   Unitary Products: walk Log Denom pos
-- statement:
--   The scalar denominator stays positive because the chord excludes the cut.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L275-L277
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L275-L277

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

theorem UnitaryProducts.walkLogDenom_pos {c t : ℝ} (hc0 : -1 < c) (hc1 : c ≤ 1) :
    0 < 1 - 2 * t * (1 - t) * (1 - c) := by sorry
