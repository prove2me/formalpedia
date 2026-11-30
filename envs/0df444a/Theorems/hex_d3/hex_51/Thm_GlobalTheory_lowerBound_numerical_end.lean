-- Prove2me | Theorems.hex_d3.hex_51.Thm_GlobalTheory_lowerBound_numerical_end
-- name    : GlobalTheory.lowerBound_numerical_end
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:52.327851+00:00
-- url     : https://prove2.me/theorems/d3510dc8-fa33-4462-bbb2-ee2d510ccf64
-- title:
--   Global Theory: lower Bound numerical end
-- statement:
--   The Global Theory construction uses the lower Bound numerical end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundNumericalEnd.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundNumericalEnd.lean#L7-L37

import Mathlib
import Definitions.hex_70.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundNumericalEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory

theorem GlobalTheory.lowerBound_numerical_end :
    ∀ (ι : Type) [Fintype ι] (P h LD D1 A K rest large₂ Λ W : ℝ) (c ub s : ι → ℝ) (N C₁ C₂ C₃ : ℝ), 0 < N → 0 ≤ h → 0 ≤ LD → 0 ≤ D1 → 0 ≤ large₂ → large₂ ≤ Λ → 0 ≤ W → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → P = h + D1 * LD * ∑ τ, (A * c τ + K * ub τ) + rest → (∀ τ, 0 ≤ c τ ∧ c τ ≤ s τ ∧ N * |ub τ| ≤ s τ) → -A ≤ C₁ * large₂ → |K| ≤ C₂ * N * Λ → |rest| ≤ C₃ * D1 * LD * W → -(C₁ + C₂ + C₃) * D1 * LD * (Λ * ∑ τ, s τ + W) ≤ P := by sorry
