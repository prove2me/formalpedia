-- Prove2me | Theorems.hex_74.hex_ca.Thm_UnitaryProducts_PaperProof_frame_product_integral
-- name    : UnitaryProducts.PaperProof.frame_product_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:12.550483+00:00
-- url     : https://prove2.me/theorems/74ca1868-4863-5eb1-a5b4-24efeffe4ddc
-- title:
--   Paper Proof: frame product integral
-- statement:
--   The second line of the rotating-frame estimate: integrate the product rule for `Q S`.
--   The exceptional sets for both evolutions and the primitive are countable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L137-L173
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L137-L173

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

theorem UnitaryProducts.PaperProof.frame_product_integral {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t) +
      I • (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t *
        frameIntegral K G V a t) = star (U b) * V b * frameIntegral K G V a b := by sorry
