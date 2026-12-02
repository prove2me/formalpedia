-- Prove2me | Theorems.hex_89.hex_63.Thm_UnitaryProducts_PaperProof_Spin_family_spectrum
-- name    : UnitaryProducts.PaperProof.Spin.family_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:52.394868+00:00
-- url     : https://prove2.me/theorems/89637e23-5a98-586f-b02f-7a18a3edcc9f
-- title:
--   Spin: family spectrum
-- statement:
--   Every sample of the precessing-spin Hamiltonian has precisely the
--   paper's eigenvalues `±ω/2`; at `ω=2π` these are `±π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L257-L267
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L257-L267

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

theorem UnitaryProducts.PaperProof.Spin.family_spectrum (ω θ s : ℝ) :
    spectrum ℂ (family ω θ s) = {((ω / 2 : ℝ) : ℂ), -((ω / 2 : ℝ) : ℂ)} := by sorry
