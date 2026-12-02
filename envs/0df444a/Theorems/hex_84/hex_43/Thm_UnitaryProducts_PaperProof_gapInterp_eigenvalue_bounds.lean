-- Prove2me | Theorems.hex_84.hex_43.Thm_UnitaryProducts_PaperProof_gapInterp_eigenvalue_bounds
-- name    : UnitaryProducts.PaperProof.gapInterp_eigenvalue_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:26.054191+00:00
-- url     : https://prove2.me/theorems/84430774-4e4a-5d43-afde-60fa7871f9ac
-- title:
--   Paper Proof: gap Interp eigenvalue bounds
-- statement:
--   Every eigenvalue of an affine sample lies in `[-1,1]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L222-L231
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L222-L231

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

theorem UnitaryProducts.PaperProof.gapInterp_eigenvalue_bounds {H₀ H₁ : 𝕄}
    (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (hn₀ : ‖H₀‖ ≤ 1) (hn₁ : ‖H₁‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (i : Fin (d + 1)) : (gapInterp_hermitian h₀ h₁ x).eigenvalues i ∈ Icc (-1 : ℝ) 1 := by sorry
