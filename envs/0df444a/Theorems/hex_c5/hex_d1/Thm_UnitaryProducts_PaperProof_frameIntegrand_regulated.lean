-- Prove2me | Theorems.hex_c5.hex_d1.Thm_UnitaryProducts_PaperProof_frameIntegrand_regulated
-- name    : UnitaryProducts.PaperProof.frameIntegrand_regulated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:43.973698+00:00
-- url     : https://prove2.me/theorems/c5d1f0b7-dd57-5139-bcdc-b16313d710ba
-- title:
--   Paper Proof: frame Integrand regulated
-- statement:
--   The continuous unitary factors preserve regulatedness of the integrand.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L39-L43
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L39-L43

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

theorem UnitaryProducts.PaperProof.frameIntegrand_regulated {K G V : ℝ → 𝕄} {a b : ℝ}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) : IsRegulated (frameIntegrand K G V) a b := by sorry
