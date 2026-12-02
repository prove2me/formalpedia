-- Prove2me | Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
-- name    : UnitaryProducts.PaperProof.radius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:18:29.605586+00:00
-- url     : https://prove2.me/theorems/a307e970-7b1e-568f-8d3d-f109931be1a3
-- title:
--   Paper Proof: radius pos
-- statement:
--   The radius is positive throughout the integration interval, indeed on the real line.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L20-L24
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L20-L24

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

theorem UnitaryProducts.PaperProof.radius_pos {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    0 < radius w v := by sorry
