-- Prove2me | Theorems.hex_a6.hex_4e.Thm_UnitaryProducts_Paper_hasDerivAt_corrected_product
-- name    : UnitaryProducts.Paper.hasDerivAt_corrected_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:42.680313+00:00
-- url     : https://prove2.me/theorems/a64ed56c-f72b-54f6-82e7-7431686c25c7
-- title:
--   Paper: has Deriv At corrected product
-- statement:
--   Equation (2.2): the product rule for the undressed correction `U† Y V`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L106-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L106-L112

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

theorem UnitaryProducts.Paper.hasDerivAt_corrected_product {U V Y : ℝ → 𝕄} {K G Yd : 𝕄} {t : ℝ}
    (hK : K.IsHermitian) (hU : HasDerivAt U (-I • (K * U t)) t)
    (hV : HasDerivAt V (-I • (G * V t)) t) (hY : HasDerivAt Y Yd t) :
    HasDerivAt (fun s ↦ star (U s) * Y s * V s)
      (star (U t) * (Yd + I • (K * Y t - Y t * G)) * V t) t := by sorry
