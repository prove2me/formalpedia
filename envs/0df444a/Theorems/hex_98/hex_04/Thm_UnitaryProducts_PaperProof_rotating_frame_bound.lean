-- Prove2me | Theorems.hex_98.hex_04.Thm_UnitaryProducts_PaperProof_rotating_frame_bound
-- name    : UnitaryProducts.PaperProof.rotating_frame_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:18.883235+00:00
-- url     : https://prove2.me/theorems/980456aa-753f-50b6-b56e-4eeff3374ea9
-- title:
--   Paper Proof: rotating frame bound
-- statement:
--   General rotating-frame bound used by the rotating-frame estimate, with `S'` in both
--   integrals. Its proof integrates `Q` and `Q S`, then uses the reverse triangle
--   inequality and unitary invariance of the norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L239-L259
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L239-L259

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

theorem UnitaryProducts.PaperProof.rotating_frame_bound {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    |‖V b - U b‖ - ‖frameIntegral K G V a b‖| ≤
      ‖∫ t in a..b, star (U t) * V t * deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ ∧
    ‖∫ t in a..b, star (U t) * V t * deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ ≤
      ∫ t in a..b, ‖deriv (frameIntegral K G V a) t * frameIntegral K G V a t‖ := by sorry
