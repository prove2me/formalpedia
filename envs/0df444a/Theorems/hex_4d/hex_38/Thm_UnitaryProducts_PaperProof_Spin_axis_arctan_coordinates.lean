-- Prove2me | Theorems.hex_4d.hex_38.Thm_UnitaryProducts_PaperProof_Spin_axis_arctan_coordinates
-- name    : UnitaryProducts.PaperProof.Spin.axis_arctan_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:19.903702+00:00
-- url     : https://prove2.me/theorems/4d382f5d-21a4-5f28-a294-ce9df168e718
-- title:
--   Spin: axis arctan coordinates
-- statement:
--   The sine and cosine of the normalized continuous-axis angle.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L902-L910
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L902-L910

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.axis_arctan_coordinates {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.cos (Real.arctan (b / a)) = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sin (Real.arctan (b / a)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by sorry
