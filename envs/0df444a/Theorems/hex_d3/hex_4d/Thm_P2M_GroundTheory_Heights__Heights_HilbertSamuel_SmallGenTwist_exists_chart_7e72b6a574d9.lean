-- Prove2me | Theorems.hex_d3.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_exists_chart_7e72b6a574d9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_exists_chart_7e72b6a574d9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:15.787253+00:00
-- url     : https://prove2.me/theorems/d34d6f4a-a7dd-5a0a-b579-5294c547dee4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist exists chart 7e72b6a574d9: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist exists chart 7e72b6a574d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist exists chart 7e72b6a574d9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist exists chart 7e72b6a574d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L20-L30

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_exists_chart_7e72b6a574d9 (y : (Σ k, ι k) → Ω) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    ∃ c : ∀ k, ι k, (∀ k, z ⟨k, c k⟩ ≠ 0) ∧ ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«exists_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_exists_chart_7e72b6a574d9
