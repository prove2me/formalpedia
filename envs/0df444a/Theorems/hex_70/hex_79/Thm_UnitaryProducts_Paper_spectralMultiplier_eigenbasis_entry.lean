-- Prove2me | Theorems.hex_70.hex_79.Thm_UnitaryProducts_Paper_spectralMultiplier_eigenbasis_entry
-- name    : UnitaryProducts.Paper.spectralMultiplier_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:42.431445+00:00
-- url     : https://prove2.me/theorems/70790dae-c9a6-598e-90a0-6d9229e3a8c1
-- title:
--   Paper: spectral Multiplier eigenbasis entry
-- statement:
--   Entries of the spectral multiplier in the Hermitian eigenbasis. This
--   internal calculus identity supports the closed cell formula in Appendix A.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExponentialDefinitions.lean#L21-L29
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExponentialDefinitions.lean#L21-L29

module
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.PaperProof UnitStepsProse

theorem UnitaryProducts.Paper.spectralMultiplier_eigenbasis_entry (Ω : 𝕄) (hΩ : Ω.IsHermitian)
    (f : ℝ → ℂ) (E : 𝕄) (p q : Fin d) :
    let V : 𝕄 := hΩ.eigenvectorUnitary
    (star V * complexSpectralMultiplier Ω hΩ f E * V) p q =
      f (hΩ.eigenvalues p - hΩ.eigenvalues q) * (star V * E * V) p q := by sorry
