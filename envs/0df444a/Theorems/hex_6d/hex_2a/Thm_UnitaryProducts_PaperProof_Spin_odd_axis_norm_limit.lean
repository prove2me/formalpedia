-- Prove2me | Theorems.hex_6d.hex_2a.Thm_UnitaryProducts_PaperProof_Spin_odd_axis_norm_limit
-- name    : UnitaryProducts.PaperProof.Spin.odd_axis_norm_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:07.477377+00:00
-- url     : https://prove2.me/theorems/6d2a2ff5-bd4e-5daf-b70c-cd2e9fce2d29
-- title:
--   Spin: odd axis norm limit
-- statement:
--   The axes in the norm display have the first-order separation asserted
--   in Example 5.2(i); the cosine defect contributes zero at that order.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1135-L1210
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1135-L1210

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

theorem UnitaryProducts.PaperProof.Spin.odd_axis_norm_limit (θ : ℝ) :
    let ζ := fun n : ℕ ↦ Real.sqrt (π ^ 2 * (n : ℝ) ^ 2 + θ ^ 2) / 2 - π * n / 2
    let α := fun n : ℕ ↦ θ / (2 * n)
    let β := fun n : ℕ ↦ Real.arctan (θ / (π * n))
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖xz (Real.cos (α n)) (-Real.sin (α n)) -
      (Real.cos (ζ n) : ℂ) • xz (Real.cos (β n)) (-Real.sin (β n))‖)
      atTop (𝓝 ((π - 2) * |θ| / (2 * π))) := by sorry
