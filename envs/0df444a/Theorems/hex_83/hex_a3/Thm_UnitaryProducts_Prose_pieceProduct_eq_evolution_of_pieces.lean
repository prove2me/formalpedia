-- Prove2me | Theorems.hex_83.hex_a3.Thm_UnitaryProducts_Prose_pieceProduct_eq_evolution_of_pieces
-- name    : UnitaryProducts.Prose.pieceProduct_eq_evolution_of_pieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:29.437635+00:00
-- url     : https://prove2.me/theorems/83a3b47e-502f-57cc-bf52-8c17434dd52f
-- title:
--   Prose: piece Product eq evolution of pieces
-- statement:
--   Section 3, proof of Theorem 3.6: the product on a nondecreasing sequence of checkpoints
--   is the final evolution value of the corresponding piecewise constant family, even when
--   checkpoints coincide.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L256-L277
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L256-L277

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.pieceProduct_eq_evolution_of_pieces {K : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hK : ∀ x ∈ Icc 0 T, (K x).IsHermitian) (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t ∧ t 0 = 0 ∧ t n = T) (G : ℕ → 𝕄)
    (hG : ∀ j < n, (G j).IsHermitian)
    (hpieces : ∀ j < n, ∀ x ∈ Ioo (t j) (t (j + 1)), K x = G j) :
    ∃ U : ℝ → 𝕄, Paper.IsEvolution K U 0 T ∧
      pieceProduct (scheduleDuration t n) G n = U T := by sorry
