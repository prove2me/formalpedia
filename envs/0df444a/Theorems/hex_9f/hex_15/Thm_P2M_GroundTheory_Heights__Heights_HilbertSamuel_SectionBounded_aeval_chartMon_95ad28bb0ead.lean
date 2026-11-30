-- Prove2me | Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:39.241107+00:00
-- url     : https://prove2.me/theorems/9f1575f6-8cf1-5e18-b034-1b9585f3eb59
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded aeval chart Mon 95ad28bb0ead: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded aeval chart Mon 95ad28bb0ead
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded aeval chart Mon 95ad28bb0ead construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded aeval chart Mon 95ad28bb0ead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L119-L121

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (d : K → ℕ) :
    aeval y (chartMon c d) = ∏ k, y ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«aeval_chartMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
