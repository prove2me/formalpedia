-- Prove2me | Theorems.hex_af.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mem_mcPts_of_gens_8f6db9a5b082
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mem_mcPts_of_gens_8f6db9a5b082
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:31:18.040983+00:00
-- url     : https://prove2.me/theorems/af62c019-169c-5a52-a012-bfcf4ab1a463
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension mem mc Pts of gens 8f6db9a5b082: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension mem mc Pts of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension mem mc Pts of gens 8f6db9a5b082 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension mem mc Pts of gens 8f6db9a5b082 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L452-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L452-L462

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mem_mcPts_of_gens_8f6db9a5b082 {y : (Σ k, ι k) → Ω} {F : Finset (MRing ι × (K → ℕ))}
    (hF : mCoordIdeal y ≤ Ideal.span ((fun p => p.1) '' (F : Set (MRing ι × (K → ℕ)))))
    {x : (Σ k, ι k) → ℂ} (hx : ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0)
    (h0 : ∀ p ∈ F, eval x (map (Int.castRingHom ℂ) p.1) = 0) : x ∈ mcPts (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«mem_mcPts_of_gens» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mem_mcPts_of_gens_8f6db9a5b082
