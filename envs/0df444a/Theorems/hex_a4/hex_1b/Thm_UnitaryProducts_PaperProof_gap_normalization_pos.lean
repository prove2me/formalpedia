-- Prove2me | Theorems.hex_a4.hex_1b.Thm_UnitaryProducts_PaperProof_gap_normalization_pos
-- name    : UnitaryProducts.PaperProof.gap_normalization_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:33.390625+00:00
-- url     : https://prove2.me/theorems/a41be383-1c6d-57e1-ab55-1838ec7b5cb2
-- title:
--   Paper Proof: gap normalization pos
-- statement:
--   The normalizing integral of a strictly positive continuous gap is positive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L271-L278
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L271-L278

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.gap_normalization_pos {Γ : ℝ → ℝ} (hΓ : ContinuousOn Γ (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Γ x) (p : ℝ) :
    0 < ∫ x in (0 : ℝ)..1, Γ x ^ (-p) := by sorry
