-- Prove2me | Theorems.hex_b4.hex_04.Thm_UnitaryProducts_Paper_walk_c0_bounds
-- name    : UnitaryProducts.Paper.walk_c0_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:34:33.86684+00:00
-- url     : https://prove2.me/theorems/b40409e1-d1d0-5c07-9192-e7dc98004b89
-- title:
--   Paper: walk c0 bounds
-- statement:
--   The endpoint coefficient satisfies $0≤c_0≤\mathcal N(w)$; useful for common-coefficient
--   bounds.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L68-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L68-L73

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts

theorem UnitaryProducts.Paper.walk_c0_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    0 ≤ frameBound w-frameBound (w/2)/2 ∧ frameBound w-frameBound (w/2)/2 ≤ frameBound w := by sorry
