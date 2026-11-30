-- Prove2me | Theorems.hex_c0.hex_74.Thm_GlobalTheory_moderate_log_factor_absorbed
-- name    : GlobalTheory.moderate_log_factor_absorbed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:25.243694+00:00
-- url     : https://prove2.me/theorems/c074f1be-192e-5971-9b6d-d55641d5de11
-- title:
--   Global Theory: moderate log factor absorbed
-- statement:
--   The Global Theory construction uses the moderate log factor absorbed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ModerateLogFactorAbsorbed.lean#L6-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ModerateLogFactorAbsorbed.lean#L6-L81

import Mathlib
import Definitions.hex_44.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ModerateLogFactorAbsorbed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory

theorem GlobalTheory.moderate_log_factor_absorbed : ∀ Cg : ℝ, ∃ n₀ : ℕ, ∀ (n f q : ℕ) (rd g b : ℝ), n₀ ≤ n → 1 ≤ f → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ rd → Real.log rd ≤ Real.exp n → Real.log f ≤ Real.sqrt n → 2 ≤ b → Real.log b ≤ Real.exp (1 / 16 * n * f * Real.log n) → 1 ≤ g → g ≤ b ^ Cg → 2 * f * q * (11 * q * Real.log (n * f * rd * g * b)) ≤ Real.exp (1 / 8 * n * f * Real.log n) ∧ 2 * (2 : ℝ) ^ q * Real.exp (-(3 / 8) * n * f * Real.log n) ≤ Real.exp (-(1 / 4) * n * f * Real.log n) := by sorry
