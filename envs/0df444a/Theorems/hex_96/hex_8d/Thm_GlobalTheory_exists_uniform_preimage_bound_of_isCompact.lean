-- Prove2me | Theorems.hex_96.hex_8d.Thm_GlobalTheory_exists_uniform_preimage_bound_of_isCompact
-- name    : GlobalTheory.exists_uniform_preimage_bound_of_isCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:24.131133+00:00
-- url     : https://prove2.me/theorems/968db76c-45c1-4ec7-b443-5fd966ab0b3f
-- title:
--   Global Theory: exists uniform preimage bound of is Compact
-- statement:
--   The Global Theory construction uses the exists uniform preimage bound of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformBoundedRightInverse.lean#L7-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformBoundedRightInverse.lean#L7-L71

import Mathlib
import Definitions.hex_ab.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformBoundedRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Topology Filter

theorem GlobalTheory.exists_uniform_preimage_bound_of_isCompact :
    ∀ (T V U : Type) [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (S : Set T), IsCompact S →
    ∀ L : T → V →ₗ[ℝ] U, (∀ v, ContinuousOn (fun t => L t v) S) → (∀ t ∈ S, Function.Surjective (L t)) →
      ∃ C : ℝ, ∀ t ∈ S, ∀ u, ∃ v, L t v = u ∧ ‖v‖ ≤ C * ‖u‖ := by sorry
