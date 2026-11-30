-- Prove2me | Theorems.hex_8e.hex_df.Thm_GlobalTheory_T_lintegral_unfolding_le_of_translate_cover
-- name    : GlobalTheory.T.lintegral_unfolding_le_of_translate_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:30:36.282058+00:00
-- url     : https://prove2.me/theorems/8edf4d2b-273f-59a8-ba97-1e7547fb8115
-- title:
--   T: lintegral unfolding le of translate cover
-- statement:
--   The T construction uses the lintegral unfolding le of translate cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralUnfoldingLeOfTranslateCoverStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralUnfoldingLeOfTranslateCoverStatement.lean#L6-L7

import Mathlib
import Definitions.hex_37.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralUnfoldingLeOfTranslateCover
import Mathlib
import Definitions.hex_58.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralUnfoldingLeOfTranslateCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_unfolding_le_of_translate_cover : ∀ (G H : Type) [Group G] [Group H] [MeasurableSpace H] [MeasurableMul H] (μ : Measure H) [μ.IsMulLeftInvariant] (ι : H →* G), Function.Injective ι → ∀ (Γ : Subgroup G) [Countable Γ] (Kc : Set H), (∀ h, ∃ δ ∈ Γ.comap ι, δ * h ∈ Kc) → ∀ F : G → ENNReal, (∀ γ : G, Measurable fun h => F (γ * ι h)) → ∑' q : Γ ⧸ ι.range.subgroupOf Γ, ∫⁻ h, F ((q.out : Γ) * ι h) ∂μ ≤ ∫⁻ h in Kc, ∑' γ : Γ, F (γ * ι h) ∂μ := by sorry
