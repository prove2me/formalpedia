-- Prove2me | Theorems.hex_d4.hex_39.Thm_UnitaryProducts_Paper_residual_display_chain
-- name    : UnitaryProducts.Paper.residual_display_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:47.094317+00:00
-- url     : https://prove2.me/theorems/d439ea9b-3984-5aa5-8b1f-65f682aa3529
-- title:
--   Paper: residual display chain
-- statement:
--   Equation (2.2), `eq:residual`: add zero, expand the corrected product
--   rule, and collect the residual. `E` is the derivative supplied by
--   `hasDerivAt_corrected_product`; taking its correction to be one supplies `D`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L132-L142
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L132-L142

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.residual_display_chain (K G U V Y Yd : 𝕄) :
    let D := I • (star U * (K - G) * V)
    let E := star U * (Yd + I • (K * Y - Y * G)) * V
    let E' := I • (star U * K * Y * V) + star U * Yd * V - I • (star U * Y * G * V)
    D = D - I • E + I • E ∧
    D - I • E + I • E = D - I • E' + I • E ∧
    D - I • E' + I • E =
      I • (star U * (K - G - Yd - I • (K * Y - Y * G)) * V) + I • E := by sorry
