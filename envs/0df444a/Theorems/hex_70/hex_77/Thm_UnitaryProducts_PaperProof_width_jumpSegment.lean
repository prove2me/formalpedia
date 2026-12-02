-- Prove2me | Theorems.hex_70.hex_77.Thm_UnitaryProducts_PaperProof_width_jumpSegment
-- name    : UnitaryProducts.PaperProof.width_jumpSegment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:16.072988+00:00
-- url     : https://prove2.me/theorems/70774145-7653-5d16-b693-494910ad06d0
-- title:
--   Paper Proof: width jump Segment
-- statement:
--   Spectral width is preserved along the affine segment, by the convex
--   upper spectral bound and the concave lower spectral bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L147-L181
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L147-L181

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

theorem UnitaryProducts.PaperProof.width_jumpSegment {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w s : ℝ}
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hs : s ∈ J) (p q : Fin d) :
    |(isHermitian_jumpSegment hA hB s).eigenvalues p -
      (isHermitian_jumpSegment hA hB s).eigenvalues q| ≤ w := by sorry
