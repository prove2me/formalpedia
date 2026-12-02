-- Prove2me | Theorems.hex_bc.hex_4b.Thm_UnitaryProducts_PaperProof_affine_eigenvalues_interval
-- name    : UnitaryProducts.PaperProof.affine_eigenvalues_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:17.885944+00:00
-- url     : https://prove2.me/theorems/bc4bc9e1-043b-500f-97ea-1e8c7390922c
-- title:
--   Paper Proof: affine eigenvalues interval
-- statement:
--   Every interpolated eigenvalue lies between the affine combinations of the
--   endpoint spectral bounds. Choosing the largest and least bounds is precisely
--   convexity of the largest eigenvalue and concavity of the least.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L91-L120
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L91-L120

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

theorem UnitaryProducts.PaperProof.affine_eigenvalues_interval {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a₀ a₁ b₀ b₁ s : ℝ}
    (hAw : ∀ p, hA.eigenvalues p ∈ Icc a₀ a₁)
    (hBw : ∀ p, hB.eigenvalues p ∈ Icc b₀ b₁)
    (hs : s ∈ J) (p : Fin d) :
    (isHermitian_jumpSegment hA hB s).eigenvalues p ∈
      Icc ((1 - s) * a₀ + s * b₀) ((1 - s) * a₁ + s * b₁) := by sorry
