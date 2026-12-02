-- Prove2me | Theorems.hex_5d.hex_ea.Thm_UnitaryProducts_PaperProof_periodic_phase_spectrum
-- name    : UnitaryProducts.PaperProof.periodic_phase_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:33.936292+00:00
-- url     : https://prove2.me/theorems/5dea1ddb-f57b-51ff-a07f-a71eba48e8dd
-- title:
--   Paper Proof: periodic phase spectrum
-- statement:
--   The inverse image of the exponential spectrum is exactly the real
--   spectrum repeated with period `2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L64-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L64-L77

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
omit [NeZero d]

theorem UnitaryProducts.PaperProof.periodic_phase_spectrum {H : 𝕄} (hH : H.IsHermitian) (θ : ℝ) :
    Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ (evol H 1) ↔
      ∃ x ∈ spectrum ℝ H, ∃ n : ℤ, θ = x + n * (2 * π) := by sorry
