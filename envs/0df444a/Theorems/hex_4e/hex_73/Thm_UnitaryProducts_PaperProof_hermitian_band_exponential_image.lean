-- Prove2me | Theorems.hex_4e.hex_73.Thm_UnitaryProducts_PaperProof_hermitian_band_exponential_image
-- name    : UnitaryProducts.PaperProof.hermitian_band_exponential_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:21.445157+00:00
-- url     : https://prove2.me/theorems/4e73ef2f-7626-5325-ac6d-b6193da79e00
-- title:
--   Paper Proof: hermitian band exponential image
-- statement:
--   Section 1.2: the image of a Hermitian band under exponentiation is a band
--   of the unitary matrix. The original real interval may extend beyond the spectral
--   span; cropping its endpoints inside one open turn preserves exactly the selected
--   eigenvalues. The resulting arc has nonempty selected and complementary spectra,
--   and neither endpoint is a unitary eigenvalue.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L200-L307
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L200-L307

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

theorem UnitaryProducts.PaperProof.hermitian_band_exponential_image {H : 𝕄} (hH : H.IsHermitian)
    {w a b : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w)
    (hin : (spectrum ℝ H ∩ Ioo a b).Nonempty)
    (hout : (spectrum ℝ H \ Ioo a b).Nonempty)
    (ha : a ∉ spectrum ℝ H) (hb : b ∉ spectrum ℝ H) :
    ∃ α β : ℝ, spectralWindowBand true (evol H 1) α β ∧
      spectrum ℂ (evol H 1) ∩ spectralWindowSet true α β =
        (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ))) '' (spectrum ℝ H ∩ Ioo a b) := by sorry
