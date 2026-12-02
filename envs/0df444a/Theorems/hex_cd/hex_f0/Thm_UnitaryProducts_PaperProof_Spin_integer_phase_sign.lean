-- Prove2me | Theorems.hex_cd.hex_f0.Thm_UnitaryProducts_PaperProof_Spin_integer_phase_sign
-- name    : UnitaryProducts.PaperProof.Spin.integer_phase_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:23.01255+00:00
-- url     : https://prove2.me/theorems/cdf0b82d-b53f-5922-96b8-bc7784d19cf9
-- title:
--   Spin: integer phase sign
-- statement:
--   Integer full-turn phases are the scalar sign, for both spectral branches.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L615-L627
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L615-L627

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

theorem UnitaryProducts.PaperProof.Spin.integer_phase_sign (T : ℕ) :
    Complex.exp (I * ((π * T : ℝ) : ℂ)) = (-1 : ℂ) ^ T ∧
      Complex.exp (I * ((-(π * T) : ℝ) : ℂ)) = (-1 : ℂ) ^ T := by sorry
