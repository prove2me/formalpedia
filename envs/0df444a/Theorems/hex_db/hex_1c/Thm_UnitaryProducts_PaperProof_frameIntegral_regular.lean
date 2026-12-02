-- Prove2me | Theorems.hex_db.hex_1c.Thm_UnitaryProducts_PaperProof_frameIntegral_regular
-- name    : UnitaryProducts.PaperProof.frameIntegral_regular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:44.665431+00:00
-- url     : https://prove2.me/theorems/db1cef45-eaf9-563f-ab4b-cf5d72791753
-- title:
--   Paper Proof: frame Integral regular
-- statement:
--   The frame integral is continuous, starts at zero, and has the displayed
--   derivative outside a countable exceptional set.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L66-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L66-L79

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

theorem UnitaryProducts.PaperProof.frameIntegral_regular {K G V : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) :
    ContinuousOn (frameIntegral K G V a) (Icc a b) ∧ frameIntegral K G V a a = 0 ∧
      ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E →
        HasDerivAt (frameIntegral K G V a) (frameIntegrand K G V t) t := by sorry
