-- Prove2me | Theorems.hex_4c.hex_d7.Thm_UnitaryProducts_PaperProof_jump_average_norm_le
-- name    : UnitaryProducts.PaperProof.jump_average_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:31.294938+00:00
-- url     : https://prove2.me/theorems/4cd7716f-97f2-5b60-8e5a-f6a247f8c078
-- title:
--   Paper Proof: jump average norm le
-- statement:
--   The norm of a mean derivative is bounded by the same uniform bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L93-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L93-L102

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
omit [CompleteSpace E]

theorem UnitaryProducts.PaperProof.jump_average_norm_le {f : ℝ → E} {a b L : ℝ} (hab : a < b)
    (hbound : ∀ s ∈ Icc a b, ‖f s‖ ≤ L) :
    ‖(1 / (b - a)) • (∫ s in a..b, f s)‖ ≤ L := by sorry
