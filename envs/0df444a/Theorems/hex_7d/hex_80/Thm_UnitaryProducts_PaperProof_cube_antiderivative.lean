-- Prove2me | Theorems.hex_7d.hex_80.Thm_UnitaryProducts_PaperProof_cube_antiderivative
-- name    : UnitaryProducts.PaperProof.cube_antiderivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:54.977057+00:00
-- url     : https://prove2.me/theorems/7d802abb-3503-5885-ada5-1a18199d88e3
-- title:
--   Paper Proof: cube antiderivative
-- statement:
--   The exact second antiderivative printed in Lemma A.2, using square roots.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L48-L52
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L48-L52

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

theorem UnitaryProducts.PaperProof.cube_antiderivative {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v / (Real.cos (w / 4) ^ 2 * Real.sqrt (radius w v)))
      (1 / Real.sqrt (radius w v) ^ 3) v := by sorry
