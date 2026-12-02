-- Prove2me | Theorems.hex_82.hex_08.Thm_UnitaryProducts_PaperProof_affine_jump_three_terms
-- name    : UnitaryProducts.PaperProof.affine_jump_three_terms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:37.5743+00:00
-- url     : https://prove2.me/theorems/820844b1-06c7-5a9d-b38b-a8cda4f47ab4
-- title:
--   Paper Proof: affine jump three terms
-- statement:
--   Add and subtract the two self-curve end values. This is the exact
--   three-term decomposition preceding the first norm inequality.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L179-L183
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L179-L183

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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.affine_jump_three_terms (A B Da Db Ea Eb : 𝕄) :
    frameOp B Db - frameOp A Da =
      frameOp B (Db - Eb) + (frameOp B Eb - frameOp A Ea) + frameOp A (Ea - Da) := by sorry
