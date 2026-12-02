-- Prove2me | Theorems.hex_9b.hex_f6.Thm_UnitaryProducts_PaperProof_centered_log_principal
-- name    : UnitaryProducts.PaperProof.centered_log_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:13.414173+00:00
-- url     : https://prove2.me/theorems/9bf6c98c-da69-5246-9250-303dd3a7401e
-- title:
--   Paper Proof: centered log principal
-- statement:
--   A centered width bound puts the exponential on the fixed arc about `1`
--   and makes the Hermitian matrix `i` times its principal logarithm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L30-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L30-L48

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centered_log_principal {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hn : ‖H‖ ≤ w / 2) :
    H = I • cfc Complex.log (evol H 1) ∧
      ∀ z ∈ spectrum ℂ (evol H 1),
        ∃ θ ∈ Icc (-w / 2) (-w / 2 + w), z = Complex.exp (-I * (θ : ℂ)) := by sorry
