-- Prove2me | Theorems.hex_81.hex_c0.Thm_UnitaryProducts_PaperProof_cube_weighted_integral
-- name    : UnitaryProducts.PaperProof.cube_weighted_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:06.553694+00:00
-- url     : https://prove2.me/theorems/81c05eef-c1b9-54a3-ad09-c742bf641754
-- title:
--   Paper Proof: cube weighted integral
-- statement:
--   The fifth line of the norm display removes the odd summand explicitly.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L105-L118
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L105-L118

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

theorem UnitaryProducts.PaperProof.cube_weighted_integral {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / Real.sqrt (radius w v) ^ 3) =
      ∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3 := by sorry
