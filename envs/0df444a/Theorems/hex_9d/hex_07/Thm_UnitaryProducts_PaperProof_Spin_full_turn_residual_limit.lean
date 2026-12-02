-- Prove2me | Theorems.hex_9d.hex_07.Thm_UnitaryProducts_PaperProof_Spin_full_turn_residual_limit
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_residual_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:06.266261+00:00
-- url     : https://prove2.me/theorems/9d075c2b-1c38-57b1-a320-8b0f464ba2ef
-- title:
--   Spin: full turn residual limit
-- statement:
--   The continuous full-turn frame factor approaches the scalar sign, by the
--   spectral residual bound and the vanishing phase defect.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L667-L684
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L667-L684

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_residual_limit (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ ‖evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2) -
      ((-1 : ℂ) ^ T) • 1‖) atTop (𝓝 0) := by sorry
