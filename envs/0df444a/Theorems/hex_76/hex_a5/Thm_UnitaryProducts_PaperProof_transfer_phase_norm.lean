-- Prove2me | Theorems.hex_76.hex_a5.Thm_UnitaryProducts_PaperProof_transfer_phase_norm
-- name    : UnitaryProducts.PaperProof.transfer_phase_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:11.68841+00:00
-- url     : https://prove2.me/theorems/76a54150-00bc-55ba-8d0b-96894c60c03c
-- title:
--   Paper Proof: transfer phase norm
-- statement:
--   The first sentence of the transfer proof: commuting endpoint phases can be
--   moved outside the leakage compression and removed by unitary invariance.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L37-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L37-L48

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.transfer_phase_norm {Pt Qt A B : 𝕄} (W : 𝕄)
    (hA : A ∈ unitary 𝕄) (hB : B ∈ unitary 𝕄)
    (hAQ : Commute A Qt) (hBP : Commute B Pt) :
    ‖(1 - Qt) * A * W * B * Pt‖ = ‖(1 - Qt) * W * Pt‖ := by sorry
