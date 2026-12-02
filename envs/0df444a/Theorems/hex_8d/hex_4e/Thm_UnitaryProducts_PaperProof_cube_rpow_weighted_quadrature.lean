-- Prove2me | Theorems.hex_8d.hex_4e.Thm_UnitaryProducts_PaperProof_cube_rpow_weighted_quadrature
-- name    : UnitaryProducts.PaperProof.cube_rpow_weighted_quadrature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:20.922349+00:00
-- url     : https://prove2.me/theorems/8d4ec0fc-7c2a-5534-b20e-1e5a1c9ecb2c
-- title:
--   Paper Proof: cube rpow weighted quadrature
-- statement:
--   The weighted transformed quadrature in the paper's literal `r^(3/2)` notation.
--   The power bridge, odd cancellation, and primitive evaluation are all used.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L230-L234
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L230-L234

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

theorem UnitaryProducts.PaperProof.cube_rpow_weighted_quadrature {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / (radius w v) ^ (3 / 2 : ℝ)) =
      1 / Real.cos (w / 4) ^ 2 := by sorry
