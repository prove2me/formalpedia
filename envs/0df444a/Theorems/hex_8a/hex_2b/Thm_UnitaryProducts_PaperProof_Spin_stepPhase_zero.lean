-- Prove2me | Theorems.hex_8a.hex_2b.Thm_UnitaryProducts_PaperProof_Spin_stepPhase_zero
-- name    : UnitaryProducts.PaperProof.Spin.stepPhase_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:54.698171+00:00
-- url     : https://prove2.me/theorems/8a2b7c7b-3abb-548f-a72f-c95dad33486d
-- title:
--   Spin: step Phase zero
-- statement:
--   The exact step phase is ω/2 at zero precession.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L60-L63
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L60-L63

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

theorem UnitaryProducts.PaperProof.Spin.stepPhase_zero {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    stepPhase ω 0 = ω / 2 := by sorry
