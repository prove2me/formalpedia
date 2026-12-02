-- Prove2me | Theorems.hex_8a.hex_88.Thm_UnitaryProducts_PaperProof_Spin_pauli_conj
-- name    : UnitaryProducts.PaperProof.Spin.pauli_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:03.662086+00:00
-- url     : https://prove2.me/theorems/8a88cbe8-675a-57a0-bfd5-5431beb906ab
-- title:
--   Spin: pauli conj
-- statement:
--   Conjugation by the rotating frame rotates the equatorial Pauli axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L190-L210
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L190-L210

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

theorem UnitaryProducts.PaperProof.Spin.pauli_conj (φ : ℝ) :
    evol Z (φ / 2) * X * evol Z (-(φ / 2)) = axis φ := by sorry
