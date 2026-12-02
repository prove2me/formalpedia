-- Prove2me | Theorems.hex_6c.hex_9c.Thm_UnitaryProducts_PaperProof_chord_norm_sq
-- name    : UnitaryProducts.PaperProof.chord_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:17.08067+00:00
-- url     : https://prove2.me/theorems/6c9cc472-b7f0-5963-9e67-8bf71860c18b
-- title:
--   Paper Proof: chord norm sq
-- statement:
--   The squared modulus of the scalar chord in the centered variable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L168-L179
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L168-L179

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

theorem UnitaryProducts.PaperProof.chord_norm_sq (φ u : ℝ) :
    ‖1 + u • (Complex.exp (-Complex.I * (φ : ℂ)) - 1)‖ ^ 2 =
      1 - (1 - (2 * u - 1) ^ 2) * Real.sin (φ / 2) ^ 2 := by sorry
