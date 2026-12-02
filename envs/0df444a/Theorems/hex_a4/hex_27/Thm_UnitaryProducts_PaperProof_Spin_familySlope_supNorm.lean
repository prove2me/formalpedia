-- Prove2me | Theorems.hex_a4.hex_27.Thm_UnitaryProducts_PaperProof_Spin_familySlope_supNorm
-- name    : UnitaryProducts.PaperProof.Spin.familySlope_supNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:35.31662+00:00
-- url     : https://prove2.me/theorems/a42775e8-5f84-56aa-a3e4-446d568c7401
-- title:
--   Spin: family Slope sup Norm
-- statement:
--   The supremum derivative norm is the same constant as its endpoint values.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1300-L1311
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1300-L1311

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

theorem UnitaryProducts.PaperProof.Spin.familySlope_supNorm {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ) :
    unitSupNorm (familySlope ω θ) = ω * |θ| / 2 := by sorry
