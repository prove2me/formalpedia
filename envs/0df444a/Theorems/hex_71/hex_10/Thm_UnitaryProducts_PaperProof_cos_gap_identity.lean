-- Prove2me | Theorems.hex_71.hex_10.Thm_UnitaryProducts_PaperProof_cos_gap_identity
-- name    : UnitaryProducts.PaperProof.cos_gap_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:58.985875+00:00
-- url     : https://prove2.me/theorems/711023bf-6758-5053-923f-888715d4a300
-- title:
--   Paper Proof: cos gap identity
-- statement:
--   The cosine denominator in the walk bounds is the sine of the quarter gap.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ScalarGapLimits.lean#L17-L19
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ScalarGapLimits.lean#L17-L19

module
public import Mathlib
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.cos_gap_identity (θ : ℝ) :
    Real.cos ((2 * π - θ) / 4) = Real.sin (θ / 4) := by sorry
