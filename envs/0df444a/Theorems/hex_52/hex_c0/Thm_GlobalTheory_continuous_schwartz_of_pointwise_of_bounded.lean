-- Prove2me | Theorems.hex_52.hex_c0.Thm_GlobalTheory_continuous_schwartz_of_pointwise_of_bounded
-- name    : GlobalTheory.continuous_schwartz_of_pointwise_of_bounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:50.19293+00:00
-- url     : https://prove2.me/theorems/52c0e492-e395-4bca-94c5-e23a559585e8
-- title:
--   Global Theory: continuous schwartz of pointwise of bounded
-- statement:
--   The Global Theory construction uses the continuous schwartz of pointwise of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBounds.lean#L50-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzContinuousOfSeminormBounds.lean#L50-L117

import Mathlib
import Definitions.hex_6e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology
open GlobalTheory

theorem GlobalTheory.continuous_schwartz_of_pointwise_of_bounded {D S : Type} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [TopologicalSpace S]
    (f : S → SchwartzMap D ℂ)
    (hpt : ∀ (n : ℕ) (x : D), Continuous fun s => iteratedFDeriv ℝ n (f s) x)
    (hbd : ∀ m n : ℕ, ∃ c : S → ℝ, Continuous c ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) :
    Continuous f := by sorry
