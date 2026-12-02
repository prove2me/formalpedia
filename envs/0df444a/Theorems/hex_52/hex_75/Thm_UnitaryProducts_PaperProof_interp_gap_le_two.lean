-- Prove2me | Theorems.hex_52.hex_75.Thm_UnitaryProducts_PaperProof_interp_gap_le_two
-- name    : UnitaryProducts.PaperProof.interp_gap_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:29.029487+00:00
-- url     : https://prove2.me/theorems/5275b596-55ee-57eb-a1b9-0e4bedd4d772
-- title:
--   Paper Proof: interp gap le two
-- statement:
--   In particular the gap above the least eigenvalue is at most two.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L244-L252
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L244-L252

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

theorem UnitaryProducts.PaperProof.interp_gap_le_two {H₀ H₁ : 𝕄} (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (hn₀ : ‖H₀‖ ≤ 1) (hn₁ : ‖H₁‖ ≤ 1) {x Γ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hΓ : IsLeastGap H₀ H₁ h₀ h₁ x Γ) : Γ ≤ 2 := by sorry
