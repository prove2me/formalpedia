-- Prove2me | Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
-- name    : UnitaryProducts.walkLogSlope_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:34.98572+00:00
-- url     : https://prove2.me/theorems/c57d164c-1dc5-5902-a369-3212ede6ec05
-- title:
--   Unitary Products: walk Log Slope closed
-- statement:
--   The closed sine quotient is the logarithm slope, including zero width.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L91-L95
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L91-L95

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

theorem UnitaryProducts.walkLogSlope_closed {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (if w = 0 then 1 else (w / 2) / Real.sin (w / 2)) = walkLogSlope w := by sorry
