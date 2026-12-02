-- Prove2me | Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
-- name    : UnitaryProducts.Prose.regulated_of_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:26:59.787335+00:00
-- url     : https://prove2.me/theorems/96aec80d-724c-5f1d-bed9-956273ead5cc
-- title:
--   Prose: regulated of continuous On
-- statement:
--   Section 2, proof of Theorem 2.2: a continuous matrix family has both required one-sided
--   limits, including the inward limits at the endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L54-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L54-L59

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
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.regulated_of_continuousOn {H : ℝ → 𝕄} {a b : ℝ}
    (hH : ContinuousOn H (Icc a b)) : Regulated H a b := by sorry
