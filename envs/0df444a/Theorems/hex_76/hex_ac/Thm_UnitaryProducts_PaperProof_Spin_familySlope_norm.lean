-- Prove2me | Theorems.hex_76.hex_ac.Thm_UnitaryProducts_PaperProof_Spin_familySlope_norm
-- name    : UnitaryProducts.PaperProof.Spin.familySlope_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:35.571151+00:00
-- url     : https://prove2.me/theorems/76accdf5-247f-5ac0-b3a5-4270bd3f40e8
-- title:
--   Spin: family Slope norm
-- statement:
--   The norm of the first derivative is constant throughout the spin path.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1294-L1297
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1294-L1297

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

theorem UnitaryProducts.PaperProof.Spin.familySlope_norm {ω : ℝ} (hω : 0 ≤ ω) (θ s : ℝ) :
    ‖familySlope ω θ s‖ = ω * |θ| / 2 := by sorry
