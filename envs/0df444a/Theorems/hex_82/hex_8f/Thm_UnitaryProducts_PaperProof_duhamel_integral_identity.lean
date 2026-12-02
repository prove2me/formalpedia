-- Prove2me | Theorems.hex_82.hex_8f.Thm_UnitaryProducts_PaperProof_duhamel_integral_identity
-- name    : UnitaryProducts.PaperProof.duhamel_integral_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:43.484232+00:00
-- url     : https://prove2.me/theorems/828f53cf-4074-5a0a-8a60-9c1c0ce2f372
-- title:
--   Paper Proof: duhamel integral identity
-- statement:
--   The Duhamel identity preceding equation (2.3): the difference of the two
--   unitary evolutions equals the integral of the interaction-picture generator
--    difference. This is Theorem 2.2 with one piece and zero correction.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L101-L116
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L101-L116

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.duhamel_integral_identity {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    star (U b) * V b - 1 = ∫ t in a..b, I • (star (U t) * (K t - G t) * V t) := by sorry
