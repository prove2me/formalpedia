-- Prove2me | Theorems.hex_d8.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_evol_family
-- name    : UnitaryProducts.PaperProof.Spin.evol_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:55.973187+00:00
-- url     : https://prove2.me/theorems/d8f4b8fd-7aed-5dd5-93d0-1c6ac97fe1aa
-- title:
--   Spin: evol family
-- statement:
--   Each sampled exponential is the conjugate of the constant-axis exponential.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L285-L288
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L285-L288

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

theorem UnitaryProducts.PaperProof.Spin.evol_family (ω θ s a : ℝ) :
    evol (family ω θ s) a = evol Z (θ * s / 2) * evol X (a * (ω / 2)) *
      evol Z (-(θ * s / 2)) := by sorry
