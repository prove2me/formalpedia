-- Prove2me | Theorems.hex_68.hex_82.Thm_UnitaryProducts_PaperProof_frame_bound_representative
-- name    : UnitaryProducts.PaperProof.frame_bound_representative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:13.345068+00:00
-- url     : https://prove2.me/theorems/68826f07-dd3e-5cec-82ce-8778a18ce68c
-- title:
--   Paper Proof: frame bound representative
-- statement:
--   Norm steps in the proof of the rotating-frame estimate: the rotating-frame bound, including the
--   norm of the unintegrated remainder between the two displayed bounds.
--   `frameIntegrand` is the regulated representative of `S'`, justified by
--   `frameIntegral_regular`; changing it on the countable exceptional set leaves
--   both integrals unchanged. No differentiability assumptions are added.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L194-L220
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L194-L220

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

theorem UnitaryProducts.PaperProof.frame_bound_representative {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    |‖V b - U b‖ - ‖frameIntegral K G V a b‖| ≤
      ‖∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t‖ ∧
    ‖∫ t in a..b, star (U t) * V t * frameIntegrand K G V t * frameIntegral K G V a t‖ ≤
      ∫ t in a..b, ‖frameIntegrand K G V t * frameIntegral K G V a t‖ := by sorry
