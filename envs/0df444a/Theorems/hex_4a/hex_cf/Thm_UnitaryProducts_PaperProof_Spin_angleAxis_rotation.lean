-- Prove2me | Theorems.hex_4a.hex_cf.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_rotation
-- name    : UnitaryProducts.PaperProof.Spin.angleAxis_rotation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:53.136596+00:00
-- url     : https://prove2.me/theorems/4acff0c9-b99b-5a07-9ee3-11109ebc3944
-- title:
--   Spin: angle Axis rotation
-- statement:
--   The elementary exponential of a unit real axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L29-L32
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L29-L32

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

theorem UnitaryProducts.PaperProof.Spin.angleAxis_rotation (α t : ℝ) :
    evol (angleAxis α) t = (Real.cos t : ℂ) • 1 -
      (I * Real.sin t : ℂ) • angleAxis α := by sorry
