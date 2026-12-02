-- Prove2me | Theorems.hex_79.hex_a7.Thm_UnitaryProducts_PaperProof_corrector_end_eigenbasis_entry
-- name    : UnitaryProducts.PaperProof.corrector_end_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:46.070873+00:00
-- url     : https://prove2.me/theorems/79a753b4-a1d4-55d6-986a-fd67e5a6e459
-- title:
--   Paper Proof: corrector end eigenbasis entry
-- statement:
--   The corrector end value in its defining eigenbasis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L243-L252
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L243-L252

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.PaperProof.corrector_end_eigenbasis_entry {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄)
    (p q : Fin d) (hdiff : |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * π) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * (periodicCorrectorData Ω hΩ D).2.1 * U) p q =
      (frameMult (hΩ.eigenvalues p - hΩ.eigenvalues q) : ℂ) * (star U * D * U) p q := by sorry
