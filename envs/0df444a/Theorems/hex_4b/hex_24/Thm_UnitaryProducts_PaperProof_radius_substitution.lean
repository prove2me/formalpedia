-- Prove2me | Theorems.hex_4b.hex_24.Thm_UnitaryProducts_PaperProof_radius_substitution
-- name    : UnitaryProducts.PaperProof.radius_substitution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:38.547944+00:00
-- url     : https://prove2.me/theorems/4b24d2d7-6f3e-5165-9973-0b6c0de7ca68
-- title:
--   Paper Proof: radius substitution
-- statement:
--   The original resolvent denominator is the centered radius after substitution.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L138-L142
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L138-L142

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

theorem UnitaryProducts.PaperProof.radius_substitution (w u : ℝ) :
    1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2)) = radius w (2 * u - 1) := by sorry
