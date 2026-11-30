-- Prove2me | Theorems.hex_6a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:51.374959+00:00
-- url     : https://prove2.me/theorems/6a97ef1a-1882-57b8-9587-100b0c243820
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded eval chart Mon 539d165d736d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded eval chart Mon 539d165d736d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded eval chart Mon 539d165d736d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded eval chart Mon 539d165d736d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L123-L125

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k) (d : K → ℕ) :
    eval z (map (Int.castRingHom ℂ) (chartMon c d)) = ∏ k, z ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«eval_chartMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
