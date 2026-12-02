-- Prove2me | Theorems.hex_6a.hex_32.Thm_UnitaryProducts_PaperProof_Spin_sampled_product
-- name    : UnitaryProducts.PaperProof.Spin.sampled_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:57.719453+00:00
-- url     : https://prove2.me/theorems/6a321067-1578-5130-a7ff-4aae63d6f492
-- title:
--   Spin: sampled product
-- statement:
--   The rotating-frame telescoping identity for an arbitrary number of samples.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L291-L311
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L291-L311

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

theorem UnitaryProducts.PaperProof.Spin.sampled_product (ω θ : ℝ) (T n : ℕ) :
    pieceProduct (fun _ ↦ 1) (fun j ↦ family ω θ ((j : ℝ) / T)) n =
      evol Z (n * (θ / (2 * T))) *
        (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) ^ n := by sorry
