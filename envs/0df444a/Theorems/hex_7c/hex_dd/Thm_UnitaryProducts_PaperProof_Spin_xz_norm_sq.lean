-- Prove2me | Theorems.hex_7c.hex_dd.Thm_UnitaryProducts_PaperProof_Spin_xz_norm_sq
-- name    : UnitaryProducts.PaperProof.Spin.xz_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:23.486472+00:00
-- url     : https://prove2.me/theorems/7cdd6dfa-7848-51bf-9522-813dc050bcf8
-- title:
--   Spin: xz norm sq
-- statement:
--   A real Pauli combination has squared norm equal to the squared length of
--   its coefficient vector.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L938-L942
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L938-L942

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

theorem UnitaryProducts.PaperProof.Spin.xz_norm_sq (a b : ℝ) : ‖xz a b‖ ^ 2 = a ^ 2 + b ^ 2 := by sorry
