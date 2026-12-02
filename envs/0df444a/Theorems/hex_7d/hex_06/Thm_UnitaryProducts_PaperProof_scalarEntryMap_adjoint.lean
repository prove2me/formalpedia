-- Prove2me | Theorems.hex_7d.hex_06.Thm_UnitaryProducts_PaperProof_scalarEntryMap_adjoint
-- name    : UnitaryProducts.PaperProof.scalarEntryMap_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:09.742344+00:00
-- url     : https://prove2.me/theorems/7d06652e-d199-5346-a0da-29191695af26
-- title:
--   Paper Proof: scalar Entry Map adjoint
-- statement:
--   Section 3.1: odd entry maps commute with the adjoint for every matrix.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L41-L46
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L41-L46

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

theorem UnitaryProducts.PaperProof.scalarEntryMap_adjoint (F : ℝ → ℝ) (hodd : Function.Odd F) (A : 𝕄) :
    (scalarEntryMap F A).conjTranspose = scalarEntryMap F A.conjTranspose := by sorry
