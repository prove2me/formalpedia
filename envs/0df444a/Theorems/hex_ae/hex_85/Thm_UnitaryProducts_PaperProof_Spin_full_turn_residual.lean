-- Prove2me | Theorems.hex_ae.hex_85.Thm_UnitaryProducts_PaperProof_Spin_full_turn_residual
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:26.6621+00:00
-- url     : https://prove2.me/theorems/ae85c99a-3a14-533a-a719-d39432fab7a7
-- title:
--   Spin: full turn residual
-- statement:
--   The two frozen-factor eigenvalues give the full-turn residual bound by
--   continuous functional calculus, as in Example 5.2(ii).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L631-L664
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L631-L664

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_residual (θ : ℝ) (T : ℕ) :
    ‖evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2) - ((-1 : ℂ) ^ T) • 1‖ ≤
      2 * |Real.sin ((Real.sqrt ((2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T) / 2)| := by sorry
