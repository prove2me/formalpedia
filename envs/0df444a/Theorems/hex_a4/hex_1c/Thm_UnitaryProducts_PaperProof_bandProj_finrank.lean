-- Prove2me | Theorems.hex_a4.hex_1c.Thm_UnitaryProducts_PaperProof_bandProj_finrank
-- name    : UnitaryProducts.PaperProof.bandProj_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:40.082162+00:00
-- url     : https://prove2.me/theorems/a41c73df-35a5-5268-a777-69dd7acda520
-- title:
--   Paper Proof: band Proj finrank
-- statement:
--   An index projector has rank equal to the number of selected eigenvalues,
--   counting multiplicity. Here rank is the dimension of its range, which is precisely the span
--   of the selected eigenvectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L41-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L41-L68

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_3e.hex_ba.Def_UnitaryProducts_PaperProof_RemTruncatedEndpoints
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.bandProj_finrank {A : 𝕄} (hA : A.IsHermitian) (S : Finset (Fin d)) :
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (bandProj S
      A)).toLinearMap.range = S.card := by sorry
