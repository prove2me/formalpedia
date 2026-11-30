-- Prove2me | Theorems.hex_66.hex_f2.Thm_GlobalTheory_small_t_log_power_bound
-- name    : GlobalTheory.small_t_log_power_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:36:03.242876+00:00
-- url     : https://prove2.me/theorems/66f2883a-9274-4239-8201-29e46f6925cd
-- title:
--   Global Theory: small t log power bound
-- statement:
--   The Global Theory construction uses the small t log power bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogPowerSqrtLeCubeRoot.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogPowerSqrtLeCubeRoot.lean#L7-L49

import Mathlib
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPowerSqrtLeCubeRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Real
open GlobalTheory

theorem GlobalTheory.small_t_log_power_bound : ∀ (A B μ K : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ μ → 0 ≤ K → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    A * (Real.log (1 / t) + B) ^ μ * t ^ ((1 : ℝ) / 2) + K * t ^ 2 ≤ t ^ ((1 : ℝ) / 3) := by sorry
