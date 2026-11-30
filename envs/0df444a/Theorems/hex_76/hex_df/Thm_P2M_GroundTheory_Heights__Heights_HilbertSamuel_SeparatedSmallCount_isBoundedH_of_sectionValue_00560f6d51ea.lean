-- Prove2me | Theorems.hex_76.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:24.004768+00:00
-- url     : https://prove2.me/theorems/76dfa868-156b-5657-a6a9-cde381baf290
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Bounded H of section Value 00560f6d51ea: P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Bounded
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Bounded H of section Value 00560f6d51ea construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count is Bounded H of section Value 00560f6d51ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L128-L143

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω} {c : ℝ}
    (hs : s ∈ chartLat y A.a τ)
    (hc : ∀ z ∈ mcPts (mCoordIdeal y), ‖sectionValue y A.a τ s z‖ ≤ c * A.h z ^ τ) :
    IsBoundedH (mCoordIdeal y) y A τ c s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SeparatedSmallCount».«isBoundedH_of_sectionValue» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea
