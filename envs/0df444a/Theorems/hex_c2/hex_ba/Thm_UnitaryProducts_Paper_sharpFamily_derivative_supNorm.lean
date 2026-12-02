-- Prove2me | Theorems.hex_c2.hex_ba.Thm_UnitaryProducts_Paper_sharpFamily_derivative_supNorm
-- name    : UnitaryProducts.Paper.sharpFamily_derivative_supNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:11.83179+00:00
-- url     : https://prove2.me/theorems/c2ba2f52-9977-54a3-a8e6-300386c7b90b
-- title:
--   Paper: sharp Family derivative sup Norm
-- statement:
--   Example 4.3: the derivative norm of the quadratic diagonal path has
--   supremum exactly two, attained at the right endpoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L158-L170
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L158-L170

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose

theorem UnitaryProducts.Paper.sharpFamily_derivative_supNorm :
    unitSupNorm (derivWithin sharpFamily (Icc (0 : ℝ) 1)) = 2 := by sorry
