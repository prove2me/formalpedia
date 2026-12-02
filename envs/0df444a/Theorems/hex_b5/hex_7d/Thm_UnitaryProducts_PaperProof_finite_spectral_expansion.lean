-- Prove2me | Theorems.hex_b5.hex_7d.Thm_UnitaryProducts_PaperProof_finite_spectral_expansion
-- name    : UnitaryProducts.PaperProof.finite_spectral_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:40.010137+00:00
-- url     : https://prove2.me/theorems/b57d7b95-6098-5fe9-b41b-8c58b18072dd
-- title:
--   Paper Proof: finite spectral expansion
-- statement:
--   The finite-dimensional spectral theorem written as the sum of its named
--   spectral projectors. Any scalar function is continuous on the finite spectrum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L54-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L54-L77

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.PaperProof.finite_spectral_expansion (U : 𝕄) (f : ℂ → ℂ) :
    cfc f U = ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
      f z • finiteSpectralProjector U z := by sorry
