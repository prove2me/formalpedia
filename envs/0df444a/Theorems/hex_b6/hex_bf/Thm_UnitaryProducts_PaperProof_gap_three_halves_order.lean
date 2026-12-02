-- Prove2me | Theorems.hex_b6.hex_bf.Thm_UnitaryProducts_PaperProof_gap_three_halves_order
-- name    : UnitaryProducts.PaperProof.gap_three_halves_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:19:35.236709+00:00
-- url     : https://prove2.me/theorems/b6bf94e1-16f4-52ff-bd50-5296506a29c8
-- title:
--   Paper Proof: gap three halves order
-- statement:
--   At `p=3/2`, the gap power in the added term is exactly the inverse gap.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L860-L863
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L860-L863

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

theorem UnitaryProducts.PaperProof.gap_three_halves_order {g T : ℝ} :
    g ^ (2 - 2 * (3 / 2 : ℝ)) / T = 1 / (T * g) := by sorry
