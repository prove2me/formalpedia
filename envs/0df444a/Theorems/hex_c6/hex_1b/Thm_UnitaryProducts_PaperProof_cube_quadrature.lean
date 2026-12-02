-- Prove2me | Theorems.hex_c6.hex_1b.Thm_UnitaryProducts_PaperProof_cube_quadrature
-- name    : UnitaryProducts.PaperProof.cube_quadrature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:00.950915+00:00
-- url     : https://prove2.me/theorems/c61bb4f1-768c-5a78-ad08-ae8cdbc34de7
-- title:
--   Paper Proof: cube quadrature
-- statement:
--   The last quadrature of Lemma A.2, from the second antiderivative and `r(±1)=1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L77-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L77-L86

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

theorem UnitaryProducts.PaperProof.cube_quadrature {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / Real.sqrt (radius w v) ^ 3) =
      1 / Real.cos (w / 4) ^ 2 := by sorry
