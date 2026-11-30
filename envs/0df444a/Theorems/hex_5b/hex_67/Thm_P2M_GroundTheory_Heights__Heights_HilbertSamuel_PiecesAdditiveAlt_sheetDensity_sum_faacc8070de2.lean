-- Prove2me | Theorems.hex_5b.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_sheetDensity_sum_faacc8070de2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_sheetDensity_sum_faacc8070de2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:17.967411+00:00
-- url     : https://prove2.me/theorems/5b67cbc9-5c8f-55ac-9ff1-24d28b899384
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt sheet Density sum faacc8070de2: P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt sheet Density sum faacc807
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt sheet Density sum faacc8070de2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pieces Additive Alt sheet Density sum faacc8070de2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPiecesAdditive.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPiecesAdditive.lean#L79-L88

import Mathlib
import Definitions.hex_6a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPiecesAdditive
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_91.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPiecesAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set MeasureTheory Manifold EmbeddingWeight
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PiecesAdditiveAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_sheetDensity_sum_faacc8070de2 (P : Ideal (MRing ι)) {e : ℕ}
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    {J : Type} [Fintype J] (c : J → ℝ) (g : J → ((Σ k, ι k) → ℂ) → ℝ) (y : Fin e → ℂ)
    (w : ((k : K) → ι k) → ℂ) :
    sheetDensity P Ψ φ (fun z => ∑ i, c i * g i z) y w = ∑ i, c i * sheetDensity P Ψ φ (g i) y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PiecesAdditiveAlt».«sheetDensity_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PiecesAdditiveAlt_sheetDensity_sum_faacc8070de2
