-- Prove2me | Theorems.hex_4e.hex_6a.Thm_UnitaryProducts_Paper_regulated_corrected_product_derivative
-- name    : UnitaryProducts.Paper.regulated_corrected_product_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:38.28577+00:00
-- url     : https://prove2.me/theorems/4e6a215d-9142-4920-b28f-cfdbeae7117c
-- title:
--   Paper: regulated corrected product derivative
-- statement:
--   Theorem 2.2, proof: continuous factors and regulated generators and derivative
--   representatives make `(U† Y V)'` regulated. Thus the paper's derivative hypothesis
--   supplies the integrability needed by the countable-exception fundamental theorem.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L117-L127
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L117-L127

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

theorem UnitaryProducts.Paper.regulated_corrected_product_derivative {a b : ℝ} {K G U V Y Yd : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hYc : ContinuousOn Y (Icc a b)) (hYdr : IsRegulated Yd a b) :
    IsRegulated (fun t ↦ star (U t) * (Yd t + I • (K t * Y t - Y t * G t)) * V t) a b := by sorry
