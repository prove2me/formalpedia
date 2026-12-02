-- Prove2me | Theorems.hex_b7.hex_f7.Thm_UnitaryProducts_PaperProof_chord_factorization
-- name    : UnitaryProducts.PaperProof.chord_factorization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:15.287141+00:00
-- url     : https://prove2.me/theorems/b7f746ce-25db-54f1-8fc5-33255df16cc3
-- title:
--   Paper Proof: chord factorization
-- statement:
--   The scalar chord factorization written before the quadratures.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L145-L165
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L145-L165

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.chord_factorization (φ u : ℝ) :
    1 + (u : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) - 1) =
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        ((Real.cos (φ / 2) : ℂ) - Complex.I * (2 * u - 1 : ℝ) * Real.sin (φ / 2)) := by sorry
