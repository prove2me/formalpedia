-- Prove2me | Theorems.hex_ab.hex_b2.Thm_UnitaryProducts_PaperProof_truncated_endpoint_equal_rank
-- name    : UnitaryProducts.PaperProof.truncated_endpoint_equal_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:41.863538+00:00
-- url     : https://prove2.me/theorems/abb24692-f355-5504-bc41-0b0cee7049a8
-- title:
--   Paper Proof: truncated endpoint equal rank
-- statement:
--   Remark 3.8: Weyl preserves the ordered indices in the actual error collar.
--   Both hull projectors therefore have rank `S.card`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L72-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L72-L88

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

theorem UnitaryProducts.PaperProof.truncated_endpoint_equal_rank {A D : 𝕄} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {S : Finset (Fin d)} (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let P := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2) A
    let Q := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2 + ‖A - D‖) D
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) P).toLinearMap.range = S.card ∧
    Module.finrank ℂ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) Q).toLinearMap.range = S.card
      := by sorry
