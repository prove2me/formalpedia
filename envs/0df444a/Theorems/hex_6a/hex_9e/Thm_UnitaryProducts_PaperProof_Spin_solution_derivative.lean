-- Prove2me | Theorems.hex_6a.hex_9e.Thm_UnitaryProducts_PaperProof_Spin_solution_derivative
-- name    : UnitaryProducts.PaperProof.Spin.solution_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:03.809264+00:00
-- url     : https://prove2.me/theorems/6a9e1565-1d35-5e45-ba9c-cc437259ded3
-- title:
--   Spin: solution derivative
-- statement:
--   Direct differentiation verifies the rotating-frame Schrödinger equation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L384-L415
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L384-L415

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

theorem UnitaryProducts.PaperProof.Spin.solution_derivative (ω θ T t : ℝ) :
    HasDerivAt (solution ω θ T)
      (-I • (family ω θ (t / T) * solution ω θ T t)) t := by sorry
