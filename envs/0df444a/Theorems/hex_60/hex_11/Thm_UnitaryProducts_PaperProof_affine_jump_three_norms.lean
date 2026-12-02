-- Prove2me | Theorems.hex_60.hex_11.Thm_UnitaryProducts_PaperProof_affine_jump_three_norms
-- name    : UnitaryProducts.PaperProof.affine_jump_three_norms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:41.070523+00:00
-- url     : https://prove2.me/theorems/6011fa2b-565c-5b8b-af37-7ccc79642c1d
-- title:
--   Paper Proof: affine jump three norms
-- statement:
--   The first displayed inequality in the jump proof is the triangle
--   inequality applied to the three-term decomposition.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L189-L193
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L189-L193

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

theorem UnitaryProducts.PaperProof.affine_jump_three_norms (A B Da Db Ea Eb : 𝕄) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      ‖frameOp B (Db - Eb)‖ + ‖frameOp B Eb - frameOp A Ea‖ + ‖frameOp A (Ea - Da)‖ := by sorry
