-- Prove2me | Theorems.hex_4c.hex_db.Thm_UnitaryProducts_PaperProof_frame_first_identity
-- name    : UnitaryProducts.PaperProof.frame_first_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:08.88529+00:00
-- url     : https://prove2.me/theorems/4cdbcde4-ce94-5f85-96cb-972d3eda0f20
-- title:
--   Paper Proof: frame first identity
-- statement:
--   The first line of the rotating-frame estimate, the fundamental theorem for `Q`.
--   This is the zero-correction instance of Theorem 2.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L111-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L111-L133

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

theorem UnitaryProducts.PaperProof.frame_first_identity {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    star (U b) * V b - 1 =
      I • ∫ t in a..b, star (U t) * V t * frameIntegrand K G V t := by sorry
