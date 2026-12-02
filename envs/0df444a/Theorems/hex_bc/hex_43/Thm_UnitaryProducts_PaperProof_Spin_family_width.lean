-- Prove2me | Theorems.hex_bc.hex_43.Thm_UnitaryProducts_PaperProof_Spin_family_width
-- name    : UnitaryProducts.PaperProof.Spin.family_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:18.637954+00:00
-- url     : https://prove2.me/theorems/bc43bd39-6346-5862-adb6-7f8d7c2ed1ed
-- title:
--   Spin: family width
-- statement:
--   Every spin Hamiltonian has spectral width at most its field strength.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1314-L1322
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1314-L1322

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

theorem UnitaryProducts.PaperProof.Spin.family_width {ω : ℝ} (hω : 0 ≤ ω) (θ s : ℝ) (i j : Fin 2) :
    |(family_hermitian ω θ s).eigenvalues i - (family_hermitian ω θ s).eigenvalues j| ≤ ω := by sorry
