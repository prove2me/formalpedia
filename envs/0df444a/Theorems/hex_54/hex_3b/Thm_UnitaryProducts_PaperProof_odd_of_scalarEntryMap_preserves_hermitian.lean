-- Prove2me | Theorems.hex_54.hex_3b.Thm_UnitaryProducts_PaperProof_odd_of_scalarEntryMap_preserves_hermitian
-- name    : UnitaryProducts.PaperProof.odd_of_scalarEntryMap_preserves_hermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:14.944075+00:00
-- url     : https://prove2.me/theorems/543b768b-34c9-55e3-970e-c4dc50b046b8
-- title:
--   Paper Proof: odd of scalar Entry Map preserves hermitian
-- statement:
--   Section 3.1: the off-diagonal pair `iy,-iy` forces oddness in dimension at least two.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L58-L78
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L58-L78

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

theorem UnitaryProducts.PaperProof.odd_of_scalarEntryMap_preserves_hermitian (hd : 2 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ A : 𝕄, A.IsHermitian → (scalarEntryMap F A).IsHermitian) :
    Function.Odd F := by sorry
