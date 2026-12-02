-- Prove2me | Theorems.hex_c6.hex_0e.Thm_UnitaryProducts_PaperProof_rayleigh_spectral_interval
-- name    : UnitaryProducts.PaperProof.rayleigh_spectral_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:14.604133+00:00
-- url     : https://prove2.me/theorems/c60ed51a-4e61-5e50-8b83-6d368c48d76c
-- title:
--   Paper Proof: rayleigh spectral interval
-- statement:
--   Spectral interval bounds give the corresponding bounds for every Rayleigh
--   quadratic form, by expansion in a fixed eigenbasis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L72-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L72-L86

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.rayleigh_spectral_interval {A : 𝕄} (hA : A.IsHermitian) {a b : ℝ}
    (hev : ∀ p, hA.eigenvalues p ∈ Icc a b) (x : EuclideanSpace ℂ (Fin d)) :
    a * ‖x‖ ^ 2 ≤ (⟪x, 𝒯 A x⟫_ℂ).re ∧
    (⟪x, 𝒯 A x⟫_ℂ).re ≤ b * ‖x‖ ^ 2 := by sorry
