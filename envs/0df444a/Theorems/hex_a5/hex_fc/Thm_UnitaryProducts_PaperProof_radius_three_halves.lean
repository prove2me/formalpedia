-- Prove2me | Theorems.hex_a5.hex_fc.Thm_UnitaryProducts_PaperProof_radius_three_halves
-- name    : UnitaryProducts.PaperProof.radius_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:33.968255+00:00
-- url     : https://prove2.me/theorems/a5fc6960-176c-5999-b569-945fbadad877
-- title:
--   Paper Proof: radius three halves
-- statement:
--   The paper's power `r^(3/2)` equals the cubed square root used in the quadratures.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L131-L135
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L131-L135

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

theorem UnitaryProducts.PaperProof.radius_three_halves {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    (radius w v) ^ (3 / 2 : ℝ) = Real.sqrt (radius w v) ^ 3 := by sorry
