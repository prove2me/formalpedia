-- Prove2me | Theorems.hex_86.hex_26.Thm_UnitaryProducts_PaperProof_affine_jump_integral_chain
-- name    : UnitaryProducts.PaperProof.affine_jump_integral_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:16:08.26749+00:00
-- url     : https://prove2.me/theorems/862678e6-d7c9-5c0b-8001-8496029dcc58
-- title:
--   Paper Proof: affine jump integral chain
-- statement:
--   The third and fourth lines of the jump estimate: integrate the middle
--   self-curve increment, then insert its pointwise derivative majorant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L237-L257
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L237-L257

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

theorem UnitaryProducts.PaperProof.affine_jump_integral_chain [NeZero d] {Ω D : ℝ → 𝕄} {Da Db : 𝕄}
    (hΩ : ∀ s ∈ J, (Ω s).IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ s (hs : s ∈ J) p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hF : ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (D s)) J)
    {g : ℝ → ℝ}
    (hbound : ∀ s ∈ J, ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) :
    ‖frameOp (Ω 1) Db - frameOp (Ω 0) Da‖ ≤
      frameBound w * (‖Db - D 1‖ + ‖D 0 - Da‖) +
        ∫ s in (0 : ℝ)..1, ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) J s‖ ∧
    ‖frameOp (Ω 1) Db - frameOp (Ω 0) Da‖ ≤
      frameBound w * (‖Db - D 1‖ + ‖D 0 - Da‖) + ∫ s in (0 : ℝ)..1, g s := by sorry
