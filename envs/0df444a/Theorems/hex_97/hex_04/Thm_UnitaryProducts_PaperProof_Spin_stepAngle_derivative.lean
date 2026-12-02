-- Prove2me | Theorems.hex_97.hex_04.Thm_UnitaryProducts_PaperProof_Spin_stepAngle_derivative
-- name    : UnitaryProducts.PaperProof.Spin.stepAngle_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:05.650962+00:00
-- url     : https://prove2.me/theorems/9704f894-2f07-52fb-bc13-423c6c59cb28
-- title:
--   Spin: step Angle derivative
-- statement:
--   The derivative of the exact discrete-axis angle at zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L179-L185
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L179-L185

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

theorem UnitaryProducts.PaperProof.Spin.stepAngle_derivative (ω : ℝ) :
    HasDerivAt (stepAngle ω) (1 / Real.sin (ω / 2)) 0 := by sorry
