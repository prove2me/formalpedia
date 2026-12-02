-- Prove2me | Theorems.hex_b8.hex_48.Thm_UnitaryProducts_PaperProof_frame_comparison_identity
-- name    : UnitaryProducts.PaperProof.frame_comparison_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:12.499563+00:00
-- url     : https://prove2.me/theorems/b848bbcc-f9e3-5d59-8d24-f7308d15ea35
-- title:
--   Paper Proof: frame comparison identity
-- statement:
--   the rotating-frame estimate: the two displayed integrations, followed by scalar algebra.
--   The same identity is the one-piece comparison `frame_comparison_from_piece`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L177-L187
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L177-L187

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_comparison_identity {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    star (U b) * V b - 1 =
      (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t) +
        I • (star (U b) * V b * frameIntegral K G V a b) := by sorry
