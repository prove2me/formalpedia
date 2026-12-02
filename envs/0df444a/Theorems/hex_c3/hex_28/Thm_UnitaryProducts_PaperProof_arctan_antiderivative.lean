-- Prove2me | Theorems.hex_c3.hex_28.Thm_UnitaryProducts_PaperProof_arctan_antiderivative
-- name    : UnitaryProducts.PaperProof.arctan_antiderivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:54.678809+00:00
-- url     : https://prove2.me/theorems/c328462d-268f-5a6f-bac6-d6480b3bd20b
-- title:
--   Paper Proof: arctan antiderivative
-- statement:
--   The exact first antiderivative printed in Lemma A.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L31-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L31-L45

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

theorem UnitaryProducts.PaperProof.arctan_antiderivative {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.arctan (v * Real.tan (w / 4)) / Real.sin (w / 2))
      (1 / (2 * radius w v)) v := by sorry
