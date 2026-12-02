-- Prove2me | Theorems.hex_be.hex_9c.Thm_UnitaryProducts_PaperProof_unframed_linear_integral
-- name    : UnitaryProducts.PaperProof.unframed_linear_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:37.212282+00:00
-- url     : https://prove2.me/theorems/be9c0ca6-09ad-5a09-a3ec-bd632145277c
-- title:
--   Paper Proof: unframed linear integral
-- statement:
--   The first-order Hamiltonian difference has zero integral on a full cell
--   before conjugating into the evolution frame.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L85-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L85-L88

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_81.hex_e8.Def_UnitaryProducts_PaperProof_CellEquations
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unframed_linear_integral (D : 𝕄) :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2), τ • D) = 0 := by sorry
