-- Prove2me | Theorems.hex_51.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_phase_cosine_quadratic
-- name    : UnitaryProducts.PaperProof.Spin.phase_cosine_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:03.982149+00:00
-- url     : https://prove2.me/theorems/51f4f076-cc55-5348-9ba4-50c1e372bc17
-- title:
--   Spin: phase cosine quadratic
-- statement:
--   The cosine defect used in Example 5.2(i) is quadratic in inverse time.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1103-L1131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1103-L1131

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

theorem UnitaryProducts.PaperProof.Spin.phase_cosine_quadratic (θ : ℝ) :
    (fun n : ℕ ↦ 1 - Real.cos (Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by sorry
