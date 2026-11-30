-- Prove2me | Theorems.hex_60.hex_12.Thm_GlobalTheory_meromorphicAt_of_pow_mul_eq
-- name    : GlobalTheory.meromorphicAt_of_pow_mul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:50.837395+00:00
-- url     : https://prove2.me/theorems/60129eae-4b56-4ed4-a308-92d8b8bae6a2
-- title:
--   Global Theory: meromorphic At of pow mul eq
-- statement:
--   The Global Theory construction uses the meromorphic At of pow mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane.lean#L6-L18

import Mathlib
import Definitions.hex_ba.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.meromorphicAt_of_pow_mul_eq {f H : ℂ → ℂ} {s₁ : ℂ} {k : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * f s)
    (hH : DifferentiableOn ℂ H (Metric.ball s₁ r)) : MeromorphicAt f s₁ := by sorry
