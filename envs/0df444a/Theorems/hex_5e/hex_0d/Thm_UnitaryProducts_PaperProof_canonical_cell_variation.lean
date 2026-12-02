-- Prove2me | Theorems.hex_5e.hex_0d.Thm_UnitaryProducts_PaperProof_canonical_cell_variation
-- name    : UnitaryProducts.PaperProof.canonical_cell_variation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:08.554158+00:00
-- url     : https://prove2.me/theorems/5e0d7b13-f4b4-5f2d-8279-b650bde17c88
-- title:
--   Paper Proof: canonical cell variation
-- statement:
--   Pointwise multiplier variation, by the series split and the mean value theorem.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L140-L171
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L140-L171

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.canonical_cell_variation (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hwa : ∀ p q, |(hH a ha).eigenvalues p - (hH a ha).eigenvalues q| ≤ w)
    (hwb : ∀ p q, |(hH b hb).eigenvalues p - (hH b hb).eigenvalues q| ≤ w) :
    ‖frameOp (H b) (Hd b) - frameOp (H a) (Hd a)‖ ≤
      (frameBound w * M + 2 * frameLip w * L ^ 2) * |b - a| := by sorry
