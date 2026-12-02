-- Prove2me | Theorems.hex_58.hex_77.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_norm
-- name    : UnitaryProducts.PaperProof.Spin.angleAxis_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:07.492857+00:00
-- url     : https://prove2.me/theorems/5877e2bd-5063-5255-94fe-1762dbd7b94b
-- title:
--   Spin: angle Axis norm
-- statement:
--   Unit axes have operator norm one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L188-L191
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L188-L191

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.angleAxis_norm (α : ℝ) : ‖angleAxis α‖ = 1 := by sorry
