-- Prove2me | Theorems.hex_d0.hex_a0.Thm_UnitaryProducts_PaperProof_affine_spectral_extrema
-- name    : UnitaryProducts.PaperProof.affine_spectral_extrema
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:18.28144+00:00
-- url     : https://prove2.me/theorems/d0a0db70-6b30-54e5-8bf4-af656b57a005
-- title:
--   Paper Proof: affine spectral extrema
-- statement:
--   The largest eigenvalue is convex and the least eigenvalue is concave,
--   as stated literally in the proof of the affine jump bound in Theorem 4.4.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L124-L143
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L124-L143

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

theorem UnitaryProducts.PaperProof.affine_spectral_extrema [NeZero d] {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {s : ℝ} (hs : s ∈ J) :
    sSup (range (isHermitian_jumpSegment hA hB s).eigenvalues) ≤
      (1 - s) * sSup (range hA.eigenvalues) + s * sSup (range hB.eigenvalues) ∧
    (1 - s) * sInf (range hA.eigenvalues) + s * sInf (range hB.eigenvalues) ≤
      sInf (range (isHermitian_jumpSegment hA hB s).eigenvalues) := by sorry
