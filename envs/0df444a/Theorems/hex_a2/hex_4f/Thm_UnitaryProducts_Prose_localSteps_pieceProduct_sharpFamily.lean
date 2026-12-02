-- Prove2me | Theorems.hex_a2.hex_4f.Thm_UnitaryProducts_Prose_localSteps_pieceProduct_sharpFamily
-- name    : UnitaryProducts.Prose.localSteps_pieceProduct_sharpFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:44.615901+00:00
-- url     : https://prove2.me/theorems/a24f1922-dba7-53a5-80bd-2d49c260a57a
-- title:
--   Prose: local Steps piece Product sharp Family
-- statement:
--   Section 4.2: the commuting sample product is the exponential of the sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L88-L96
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean#L88-L96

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

theorem UnitaryProducts.Prose.localSteps_pieceProduct_sharpFamily (T : ℝ) (N n : ℕ) :
    UnitaryProducts.pieceProduct (fun _ ↦ 1) (fun j ↦ (T / N) • sharpFamily (j / N)) n =
      UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1])
        (∑ j ∈ Finset.range n, T / N * ((j : ℝ) / N) ^ 2) := by sorry
