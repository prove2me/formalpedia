-- Prove2me | Theorems.hex_6d.hex_c2.Thm_UnitaryProducts_PaperProof_Spin_step_closed
-- name    : UnitaryProducts.PaperProof.Spin.step_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:50.390238+00:00
-- url     : https://prove2.me/theorems/6dc26e4e-0f70-5fc3-86be-9133c5e025e7
-- title:
--   Spin: step closed
-- statement:
--   Multiplying out the three factors gives the axis formula in the
--   paragraph following Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L218-L242
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L218-L242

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

theorem UnitaryProducts.PaperProof.Spin.step_closed (ω ε : ℝ) :
    step ω ε = (Real.cos (ω / 2) * Real.cos ε : ℂ) • 1 -
      I • ((Real.sin (ω / 2) * Real.cos ε : ℂ) • X - (Real.sin ε : ℂ) • Z) := by sorry
