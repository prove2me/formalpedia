-- Prove2me | Theorems.hex_b9.hex_e9.Thm_UnitaryProducts_PaperProof_spectral_span_le
-- name    : UnitaryProducts.PaperProof.spectral_span_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:22:48.880368+00:00
-- url     : https://prove2.me/theorems/b9e91f89-d5a1-5f90-9d49-d23a654b7a7f
-- title:
--   Paper Proof: spectral span le
-- statement:
--   The width condition bounds the distance between the extreme eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L80-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L80-L86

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

theorem UnitaryProducts.PaperProof.spectral_span_le {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w) :
    (-spectralBottom (-H)) - spectralBottom H ≤ w := by sorry
