-- Prove2me | Theorems.hex_a1.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_sum_a1a49cb86d2a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_sum_a1a49cb86d2a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:44.923797+00:00
-- url     : https://prove2.me/theorems/a1beb0c3-337f-46c6-831f-7ca16aa81794
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At sum a1a49cb86d2a: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At su
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At sum a1a49cb86d2a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value is Value At sum a1a49cb86d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L19-L27

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_sum_a1a49cb86d2a {α : Type*} (s : Finset α) {f : α → Ω} {g : α → ℂ}
    (h : ∀ a ∈ s, IsValueAt y (f a) z (g a)) : IsValueAt y (∑ a ∈ s, f a) z (∑ a ∈ s, g a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«isValueAt_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_sum_a1a49cb86d2a
