-- Prove2me | Theorems.hex_b1.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step
-- name    : UnitaryProducts.PaperProof.Spin.half_turn_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:21.425151+00:00
-- url     : https://prove2.me/theorems/b1b70de4-970f-5f38-ad50-66839b6a990b
-- title:
--   Spin: half turn step
-- statement:
--   At width π the symmetric step has the tilted involutive Pauli axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L773-L790
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L773-L790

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

theorem UnitaryProducts.PaperProof.Spin.half_turn_step (ε : ℝ) :
    step π ε = evol (xz (Real.cos ε) (-Real.sin ε)) (π / 2) := by sorry
