-- Prove2me | Theorems.hex_d4.hex_85.Thm_UnitaryProducts_PaperProof_truncated_endpoint_norm_identity
-- name    : UnitaryProducts.PaperProof.truncated_endpoint_norm_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:40.288844+00:00
-- url     : https://prove2.me/theorems/d4859697-683a-5f1d-8edf-39d776239f51
-- title:
--   Paper Proof: truncated endpoint norm identity
-- statement:
--   Remark 3.8, Exercise VII.1.11 and Davis–Kahan in the stated endpoint setting:
--   the full projector difference equals the directed difference, followed by its
--   `ε/(Γ-ε)` bound. The companion rank theorem verifies the equal-rank premise.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L141-L155
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RemTruncatedEndpoints.lean#L141-L155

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

theorem UnitaryProducts.PaperProof.truncated_endpoint_norm_identity {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {S : Finset (Fin d)}
    (hS : IsBand hA S) (he : ‖A - D‖ < bandGap hA hS / 2) :
    let a := S.inf' hS.1 hA.eigenvalues
    let b := S.sup' hS.1 hA.eigenvalues
    let P := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2) A
    let Q := UnitaryProducts.windowProj ((a + b) / 2) ((b - a) / 2 + ‖A - D‖) D
    ‖P - Q‖ = ‖(1 - Q) * P‖ ∧
      ‖(1 - Q) * P‖ ≤ ‖A - D‖ / (bandGap hA hS - ‖A - D‖) := by sorry
