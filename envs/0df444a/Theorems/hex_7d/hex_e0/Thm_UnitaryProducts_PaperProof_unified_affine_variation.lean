-- Prove2me | Theorems.hex_7d.hex_e0.Thm_UnitaryProducts_PaperProof_unified_affine_variation
-- name    : UnitaryProducts.PaperProof.unified_affine_variation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:20.292862+00:00
-- url     : https://prove2.me/theorems/7de024b4-37f0-5e7c-b133-739f2af8918d
-- title:
--   Paper Proof: unified affine variation
-- statement:
--   Integrate the unified derivative bound along the paper's affine segment.
--   The explicit pointwise input is supplied by Lemma A.3(i). The generator
--   derivative is the difference of adjacent samples.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L186-L228
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean#L186-L228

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

theorem UnitaryProducts.PaperProof.unified_affine_variation [NeZero d] {A B Da Db : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J, ∃ Fd : 𝕄,
      HasDerivWithinAt (fun t ↦ frameOp (jumpSegment A B t) (jumpSegment Da Db t)) Fd J s ∧
      ‖Fd‖ ≤ frameBound w * ‖Db - Da‖ + 2 * frameLip w *
        ‖B - A‖ * ‖jumpSegment Da Db s‖) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * ‖Db - Da‖ + 2 * frameLip w * ‖B - A‖ * max ‖Da‖ ‖Db‖ := by sorry
