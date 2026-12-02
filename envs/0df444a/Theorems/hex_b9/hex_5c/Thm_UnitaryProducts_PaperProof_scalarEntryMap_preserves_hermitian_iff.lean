-- Prove2me | Theorems.hex_b9.hex_5c.Thm_UnitaryProducts_PaperProof_scalarEntryMap_preserves_hermitian_iff
-- name    : UnitaryProducts.PaperProof.scalarEntryMap_preserves_hermitian_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:07:09.838641+00:00
-- url     : https://prove2.me/theorems/b95c117b-0866-5791-a96e-d4dacb57878a
-- title:
--   Paper Proof: scalar Entry Map preserves hermitian iff
-- statement:
--   Section 3.1: for `d ≥ 2`, oddness is exactly preservation of Hermitian matrices.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L81-L84
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L81-L84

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

theorem UnitaryProducts.PaperProof.scalarEntryMap_preserves_hermitian_iff (hd : 2 ≤ d) (F : ℝ → ℝ) :
    (∀ A : 𝕄, A.IsHermitian → (scalarEntryMap F A).IsHermitian) ↔ Function.Odd F := by sorry
