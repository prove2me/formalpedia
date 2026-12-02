-- Prove2me | Theorems.hex_d6.hex_56.Thm_UnitaryProducts_PaperProof_Spin_phase_cos_ne_endpoints
-- name    : UnitaryProducts.PaperProof.Spin.phase_cos_ne_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:48.415782+00:00
-- url     : https://prove2.me/theorems/d656d5f5-05f7-5b17-83fb-45e8a816a933
-- title:
--   Spin: phase cos ne endpoints
-- statement:
--   Inside the admissible width interval the base phase stays away from both
--   endpoints of arccos, as its sine is strictly positive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L42-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L42-L57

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

theorem UnitaryProducts.PaperProof.Spin.phase_cos_ne_endpoints {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    Real.cos (ω / 2) ≠ -1 ∧ Real.cos (ω / 2) ≠ 1 := by sorry
