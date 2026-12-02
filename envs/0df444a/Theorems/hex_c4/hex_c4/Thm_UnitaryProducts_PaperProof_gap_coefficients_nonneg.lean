-- Prove2me | Theorems.hex_c4.hex_c4.Thm_UnitaryProducts_PaperProof_gap_coefficients_nonneg
-- name    : UnitaryProducts.PaperProof.gap_coefficients_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:36:27.730899+00:00
-- url     : https://prove2.me/theorems/c4c47e12-9bb4-5640-8ff4-9c8c4c379fbb
-- title:
--   Paper Proof: gap coefficients nonneg
-- statement:
--   The three coefficients in the width-two comparison are nonnegative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L442-L455
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L442-L455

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

theorem UnitaryProducts.PaperProof.gap_coefficients_nonneg :
    0 ≤ cellConstant 2 ∧ 0 ≤ frameMult 2 ∧
    0 ≤ cellConstant 2 / 4 + 1 / 64 + 2 * deriv frameMult 2 := by sorry
