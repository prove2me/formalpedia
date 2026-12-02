-- Prove2me | Theorems.hex_b9.hex_a8.Thm_UnitaryProducts_PaperProof_Spin_spin_jump_quadratic
-- name    : UnitaryProducts.PaperProof.Spin.spin_jump_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:26:49.62516+00:00
-- url     : https://prove2.me/theorems/b9a8a69f-fbe9-5bfb-aa7b-90f161775707
-- title:
--   Spin: spin jump quadratic
-- statement:
--   The jump contribution is quadratic in the angular speed, as asserted
--   in the optimality paragraph following Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1326-L1345
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1326-L1345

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

theorem UnitaryProducts.PaperProof.Spin.spin_jump_quadratic {ω w : ℝ} (hω : 0 ≤ ω) (hωw : ω ≤ w)
    (hw : w < 2 * π) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.Icc 1 T, ‖paperClockJump (family ω θ) (familySlope ω θ) T j‖) ≤
      (1 / T : ℝ) *
        (Corrector.frameMult w * ω / 2 +
          (2 * deriv Corrector.frameMult w) * ω ^ 2 / 4) * θ ^ 2 := by sorry
