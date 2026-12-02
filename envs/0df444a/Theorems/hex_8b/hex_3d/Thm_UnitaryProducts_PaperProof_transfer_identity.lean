-- Prove2me | Theorems.hex_8b.hex_3d.Thm_UnitaryProducts_PaperProof_transfer_identity
-- name    : UnitaryProducts.PaperProof.transfer_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:11.653674+00:00
-- url     : https://prove2.me/theorems/8b3dfb9d-24f4-5281-bba7-5c0c6ab5a639
-- title:
--   Paper Proof: transfer identity
-- statement:
--   The three-term identity in the proof of Proposition 2.4 (`prop:transfer`), in the
--   same order as the paper: evolution error, final projector error, initial error.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L29-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L29-L33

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

theorem UnitaryProducts.PaperProof.transfer_identity (P Q Pt Qt U W A B : 𝕄) :
    (1 - Qt) * A * W * B * Pt - (1 - Q) * U * P =
      (1 - Qt) * (A * W * B - U) * Pt +
        (Q - Qt) * U * P + (1 - Qt) * U * (Pt - P) := by sorry
