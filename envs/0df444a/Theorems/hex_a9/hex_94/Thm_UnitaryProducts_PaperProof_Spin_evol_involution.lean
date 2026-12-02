-- Prove2me | Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
-- name    : UnitaryProducts.PaperProof.Spin.evol_involution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:37:58.668846+00:00
-- url     : https://prove2.me/theorems/a994203f-b27b-5eba-a08d-1517b2476892
-- title:
--   Spin: evol involution
-- statement:
--   The elementary exponential formula used in the inline identity of Example 5.2.
--   The spectral mapping theorem reduces the calculation to the scalar values ±1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L43-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L43-L80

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

theorem UnitaryProducts.PaperProof.Spin.evol_involution {d : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ} (hN : N.IsHermitian) (hNN : N * N = 1)
    (a : ℝ) :
    evol N a = (Real.cos a : ℂ) • 1 - (I * Real.sin a) • N := by sorry
