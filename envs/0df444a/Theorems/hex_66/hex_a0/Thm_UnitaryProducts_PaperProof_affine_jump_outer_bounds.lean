-- Prove2me | Theorems.hex_66.hex_a0.Thm_UnitaryProducts_PaperProof_affine_jump_outer_bounds
-- name    : UnitaryProducts.PaperProof.affine_jump_outer_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:40.575325+00:00
-- url     : https://prove2.me/theorems/66a0939b-b0da-53f5-812d-7527ce23d445
-- title:
--   Paper Proof: affine jump outer bounds
-- statement:
--   The second displayed inequality bounds the two outer terms by the
--   positive-series multiplier norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L199-L211
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L199-L211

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

theorem UnitaryProducts.PaperProof.affine_jump_outer_bounds [NeZero d] {A B Da Db Ea Eb : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * (‖Db - Eb‖ + ‖Ea - Da‖) + ‖frameOp B Eb - frameOp A Ea‖ := by sorry
