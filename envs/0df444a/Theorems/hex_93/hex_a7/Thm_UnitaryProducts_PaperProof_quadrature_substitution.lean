-- Prove2me | Theorems.hex_93.hex_a7.Thm_UnitaryProducts_PaperProof_quadrature_substitution
-- name    : UnitaryProducts.PaperProof.quadrature_substitution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:09.908292+00:00
-- url     : https://prove2.me/theorems/93a7447a-5ee7-5172-a842-34a6265fc2ac
-- title:
--   Paper Proof: quadrature substitution
-- statement:
--   The substitution in the second and fourth lines, before cancelling odd terms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L121-L128
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L121-L128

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

theorem UnitaryProducts.PaperProof.quadrature_substitution (w : ℝ) :
    (∫ u : ℝ in (0 : ℝ)..1, 1 / radius w (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) / Real.sqrt (radius w (2 * u - 1)) ^ 3) =
      (1 / 2 : ℝ) * ∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3 := by sorry
