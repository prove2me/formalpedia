-- Prove2me | Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian
-- name    : UnitaryProducts.PaperProof.scalarEntryMap_and_error_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:15.719721+00:00
-- url     : https://prove2.me/theorems/da0d0718-f4be-58f3-a3ba-8cd33f55a64c
-- title:
--   Paper Proof: scalar Entry Map and error is Hermitian
-- statement:
--   Section 3.1: the truncated sample and its error are Hermitian.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L49-L55
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L49-L55

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.scalarEntryMap_and_error_isHermitian (F : ℝ → ℝ) (hodd : Function.Odd F)
    {A : 𝕄} (hA : A.IsHermitian) :
    (scalarEntryMap F A).IsHermitian ∧ (A - scalarEntryMap F A).IsHermitian := by sorry
