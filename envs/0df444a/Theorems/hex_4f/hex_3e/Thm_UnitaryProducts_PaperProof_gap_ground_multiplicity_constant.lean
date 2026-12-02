-- Prove2me | Theorems.hex_4f.hex_3e.Thm_UnitaryProducts_PaperProof_gap_ground_multiplicity_constant
-- name    : UnitaryProducts.PaperProof.gap_ground_multiplicity_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:17:09.258241+00:00
-- url     : https://prove2.me/theorems/4f3e47db-a376-54d2-9628-5b61f1f88901
-- title:
--   Paper Proof: gap ground multiplicity constant
-- statement:
--   The multiplicity of the ground eigenvalue is constant along the path.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L143-L156
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L143-L156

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

theorem UnitaryProducts.PaperProof.gap_ground_multiplicity_constant {H₀ H₁ : 𝕄}
    (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian) (Γ : ℝ → ℝ) {g : ℝ}
    (hg : 0 < g) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, IsLeastGap H₀ H₁ h₀ h₁ x (Γ x))
    (hlow : ∀ x ∈ Icc (0 : ℝ) 1, g ≤ Γ x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (Finset.univ.filter fun k ↦ gapEigen H₀ H₁ h₀ h₁ k x =
      gapEigen H₀ H₁ h₀ h₁ (Fin.last d) x).card =
    (Finset.univ.filter fun k ↦ gapEigen H₀ H₁ h₀ h₁ k y =
      gapEigen H₀ H₁ h₀ h₁ (Fin.last d) y).card := by sorry
