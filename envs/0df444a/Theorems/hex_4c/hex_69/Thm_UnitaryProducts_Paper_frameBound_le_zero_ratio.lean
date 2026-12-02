-- Prove2me | Theorems.hex_4c.hex_69.Thm_UnitaryProducts_Paper_frameBound_le_zero_ratio
-- name    : UnitaryProducts.Paper.frameBound_le_zero_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:06.482303+00:00
-- url     : https://prove2.me/theorems/4c69e0e8-e014-5da7-a494-20d3f5d6d351
-- title:
--   Paper: frame Bound le zero ratio
-- statement:
--   $\mathcal N(w) \le (\pi^2/3)/(4\pi^2 - w^2)$: termwise
--   $2/(4\pi^2n^2 - w^2) \le 2/(4\pi^2 - w^2) \cdot 1/n^2$, summed with $\zeta(2) = \pi^2/6$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivativeBounds.lean#L65-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivativeBounds.lean#L65-L74

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex UnitaryProducts.Corrector UnitaryProducts Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.frameBound_le_zero_ratio {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    frameBound w ≤ (π^2/3)/(4 * π^2-w ^ 2) := by sorry
