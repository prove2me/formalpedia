-- Prove2me | Theorems.hex_8c.hex_78.Thm_UnitaryProducts_PaperProof_Spin_full_turn_factor
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:58.850885+00:00
-- url     : https://prove2.me/theorems/8c78c802-be40-5060-bcda-84a82207ab26
-- title:
--   Spin: full turn factor
-- statement:
--   The sampled full-turn exponential is scalar because both spectral phases are -1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L360-L378
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L360-L378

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_factor (θ s : ℝ) :
    evol (family (2 * π) θ s) 1 = -1 := by sorry
