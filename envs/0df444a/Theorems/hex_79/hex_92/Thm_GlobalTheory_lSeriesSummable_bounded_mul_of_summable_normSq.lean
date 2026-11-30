-- Prove2me | Theorems.hex_79.hex_92.Thm_GlobalTheory_lSeriesSummable_bounded_mul_of_summable_normSq
-- name    : GlobalTheory.lSeriesSummable_bounded_mul_of_summable_normSq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:19.349678+00:00
-- url     : https://prove2.me/theorems/79924e32-7151-5d80-88e5-0ded3a9aea4d
-- title:
--   Global Theory: l Series Summable bounded mul of summable norm Sq
-- statement:
--   The Global Theory construction uses the l Series Summable bounded mul of summable norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableBoundedMulOfSummableNormSq.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableBoundedMulOfSummableNormSq.lean#L6-L31

import Mathlib
import Definitions.hex_34.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory

theorem GlobalTheory.lSeriesSummable_bounded_mul_of_summable_normSq :
    ∀ (e : ℕ) (θ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖θ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → LSeriesSummable (fun n : ℕ => θ n * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by sorry
