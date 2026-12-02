-- Prove2me | Theorems.hex_5a.hex_ab.Thm_UnitaryProducts_PaperProof_Spin_family_derivWithin_norm
-- name    : UnitaryProducts.PaperProof.Spin.family_derivWithin_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:32.214661+00:00
-- url     : https://prove2.me/theorems/5aabd6bb-569c-56ea-a1b7-29a30b65a743
-- title:
--   Spin: family deriv Within norm
-- statement:
--   The endpoint derivative norms used in the statement of Example 5.2(i).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L811-L816
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L811-L816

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

theorem UnitaryProducts.PaperProof.Spin.family_derivWithin_norm {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (family ω θ) (Icc (0 : ℝ) 1) s‖ = ω * |θ| / 2 := by sorry
