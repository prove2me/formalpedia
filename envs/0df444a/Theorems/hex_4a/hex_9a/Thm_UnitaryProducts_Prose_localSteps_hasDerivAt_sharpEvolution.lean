-- Prove2me | Theorems.hex_4a.hex_9a.Thm_UnitaryProducts_Prose_localSteps_hasDerivAt_sharpEvolution
-- name    : UnitaryProducts.Prose.localSteps_hasDerivAt_sharpEvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:27:28.924286+00:00
-- url     : https://prove2.me/theorems/4a9a4c33-6d00-5958-ad65-32646c7f364b
-- title:
--   Prose: local Steps has Deriv At sharp Evolution
-- statement:
--   Section 4.2: derivative of the explicit quadratic-family evolution.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L73-L85
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L73-L85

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
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper

theorem UnitaryProducts.Prose.localSteps_hasDerivAt_sharpEvolution {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (t ^ 3 / (3 * T ^ 2)))
      (-I • (sharpFamily (t / T) *
        UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (t ^ 3 / (3 * T ^ 2)))) t := by sorry
