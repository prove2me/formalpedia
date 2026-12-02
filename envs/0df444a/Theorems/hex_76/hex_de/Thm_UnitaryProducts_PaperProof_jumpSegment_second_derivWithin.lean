-- Prove2me | Theorems.hex_76.hex_de.Thm_UnitaryProducts_PaperProof_jumpSegment_second_derivWithin
-- name    : UnitaryProducts.PaperProof.jumpSegment_second_derivWithin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:35.158804+00:00
-- url     : https://prove2.me/theorems/76def723-cbb5-59c2-ac39-6b5c4583524b
-- title:
--   Paper Proof: jump Segment second deriv Within
-- statement:
--   The affine interpolant has zero second derivative, including its
--   one-sided values at the ends of the normalized cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L122-L126
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L122-L126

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

theorem UnitaryProducts.PaperProof.jumpSegment_second_derivWithin (A B : 𝕄) {s : ℝ} (hs : s ∈ J) :
    derivWithin (derivWithin (jumpSegment A B) J) J s = 0 := by sorry
