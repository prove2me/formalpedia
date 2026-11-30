-- Prove2me | Theorems.hex_84.hex_1c.Thm_GlobalTheory_DivConvSum_lSeriesSummable_mul_divisorSum
-- name    : GlobalTheory.DivConvSum.lSeriesSummable_mul_divisorSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:40.906604+00:00
-- url     : https://prove2.me/theorems/841c09e5-2cdd-46a8-a5ef-000c38eb76fd
-- title:
--   Div Conv Sum: l Series Summable mul divisor Sum
-- statement:
--   The Div Conv Sum construction uses the l Series Summable mul divisor Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSum.lean#L26-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSum.lean#L26-L65

import Mathlib
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableCardDivisorsSqDivOneAddRpow
import Definitions.hex_78.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory GlobalTheory.DivConvSum

theorem GlobalTheory.DivConvSum.lSeriesSummable_mul_divisorSum :
    ∀ (e : ℕ) (ψ θ g b : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → (∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2) → LSeriesSummable (fun n : ℕ => g n * b n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by sorry
