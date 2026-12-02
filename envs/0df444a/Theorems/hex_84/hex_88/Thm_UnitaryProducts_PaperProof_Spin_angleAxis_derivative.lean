-- Prove2me | Theorems.hex_84.hex_88.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_derivative
-- name    : UnitaryProducts.PaperProof.Spin.angleAxis_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:03.78008+00:00
-- url     : https://prove2.me/theorems/84884e48-b7f9-532b-a333-f47bf8ca679a
-- title:
--   Spin: angle Axis derivative
-- statement:
--   Differentiating a unit axis at angle zero gives its Z component.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L167-L176
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L167-L176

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

theorem UnitaryProducts.PaperProof.Spin.angleAxis_derivative {α : ℝ → ℝ} {a : ℝ}
    (hα : HasDerivAt α a 0) (hzero : α 0 = 0) :
    HasDerivAt (fun ε ↦ angleAxis (α ε)) ((-a) • Z) 0 := by sorry
