-- Prove2me | Theorems.hex_89.hex_99.Thm_GlobalTheory_SchwartzSum_hasSum_of_summable_seminorms
-- name    : GlobalTheory.SchwartzSum.hasSum_of_summable_seminorms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:46:52.177563+00:00
-- url     : https://prove2.me/theorems/8999ad38-70aa-5c3e-93f3-d8ef417eb0ef
-- title:
--   Schwartz Sum: has Sum of summable seminorms
-- statement:
--   The Schwartz Sum construction uses the has Sum of summable seminorms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzSeries.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzSeries.lean#L10-L41

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped SchwartzMap Topology
open GlobalTheory
open GlobalTheory.SchwartzSum

theorem GlobalTheory.SchwartzSum.hasSum_of_summable_seminorms :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type}
    (u : ι → SchwartzMap V ℂ), (∀ k n : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ k n (u i))) →
    ∃ F : SchwartzMap V ℂ, (∀ x, HasSum (fun i => u i x) (F x)) ∧
      ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, HasSum (fun i => T (u i)) (T F) := by sorry
