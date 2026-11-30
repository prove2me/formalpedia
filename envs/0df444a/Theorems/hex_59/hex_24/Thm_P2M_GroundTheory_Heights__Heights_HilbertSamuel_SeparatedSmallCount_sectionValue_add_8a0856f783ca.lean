-- Prove2me | Theorems.hex_59.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:48.613546+00:00
-- url     : https://prove2.me/theorems/592461d5-df3a-5761-9bb3-4c729dfdae07
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count section Value add 8a0856f783ca: P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count section Value add 8a08
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count section Value add 8a0856f783ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count section Value add 8a0856f783ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L111-L116

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s t : Ω} {z : (Σ k, ι k) → ℂ}
    (hs : s ∈ chartLat y a τ) (ht : t ∈ chartLat y a τ) (hz : z ∈ mcPts (mCoordIdeal y)) :
    sectionValue y a τ (s + t) z = sectionValue y a τ s z + sectionValue y a τ t z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SeparatedSmallCount».«sectionValue_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_add_8a0856f783ca
