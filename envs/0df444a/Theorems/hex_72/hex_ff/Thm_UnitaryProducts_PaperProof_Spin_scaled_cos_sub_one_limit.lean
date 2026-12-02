-- Prove2me | Theorems.hex_72.hex_ff.Thm_UnitaryProducts_PaperProof_Spin_scaled_cos_sub_one_limit
-- name    : UnitaryProducts.PaperProof.Spin.scaled_cos_sub_one_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:03.499186+00:00
-- url     : https://prove2.me/theorems/72ff9510-7e14-5864-ae3b-25c6e44497ad
-- title:
--   Spin: scaled cos sub one limit
-- statement:
--   A small angle with bounded first-order scaling has cosine defect
--   negligible at first order.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1084-L1100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1084-L1100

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

theorem UnitaryProducts.PaperProof.Spin.scaled_cos_sub_one_limit {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.cos (x n) - 1)) atTop (𝓝 0) := by sorry
