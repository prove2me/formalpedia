-- Prove2me | Theorems.hex_9d.hex_40.Thm_UnitaryProducts_PaperProof_cell_eigenbasis_entry
-- name    : UnitaryProducts.PaperProof.cell_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:33.519358+00:00
-- url     : https://prove2.me/theorems/9d40c995-5912-5f39-9844-4e210a7927e3
-- title:
--   Paper Proof: cell eigenbasis entry
-- statement:
--   Entrywise conjugation in an eigenbasis: the phase is the eigenvalue
--   difference, multiplied by the local time and the corresponding entry.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L27-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CellEquations.lean#L27-L46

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

theorem UnitaryProducts.PaperProof.cell_eigenbasis_entry (lam : Fin d → ℝ) (D : 𝕄) (τ : ℝ) (p q : Fin d) :
    (evol (diagonal (fun k ↦ (lam k : ℂ))) (-τ) * (τ • D) *
      evol (diagonal (fun k ↦ (lam k : ℂ))) τ) p q =
      (τ : ℂ) * Complex.exp (I * τ * (lam p - lam q)) * D p q := by sorry
