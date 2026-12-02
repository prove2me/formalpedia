-- Prove2me | Theorems.hex_67.hex_5f.Thm_UnitaryProducts_PaperProof_centered_sigma
-- name    : UnitaryProducts.PaperProof.centered_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:47.238186+00:00
-- url     : https://prove2.me/theorems/675f6732-332d-50b1-86a9-22ac743ea90f
-- title:
--   Paper Proof: centered sigma
-- statement:
--   The variation `Σ_T` is invariant under the linear scalar centering used
--   in the proof of Theorem 4.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L291-L311
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L291-L311

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centered_sigma (H D : ℝ → 𝕄) (T : ℕ) (b : ℝ) {w : ℝ}
    (hw : w < 2 * π)
    (hH : IsTimeDepHamiltonian H)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    (∑ j ∈ Finset.range T,
      ‖frameOp (H ((j + 1 : ℕ) / T) - (b * ((j + 1 : ℕ) / T)) • (1 : 𝕄))
          (D ((j + 1 : ℕ) / T) - b • (1 : 𝕄)) -
        frameOp (H ((j : ℝ) / T) - (b * ((j : ℝ) / T)) • (1 : 𝕄))
          (D ((j : ℝ) / T) - b • (1 : 𝕄))‖) =
      ∑ j ∈ Finset.range T,
        ‖frameOp (H ((j + 1 : ℕ) / T)) (D ((j + 1 : ℕ) / T)) -
          frameOp (H ((j : ℝ) / T)) (D ((j : ℝ) / T))‖ := by sorry
