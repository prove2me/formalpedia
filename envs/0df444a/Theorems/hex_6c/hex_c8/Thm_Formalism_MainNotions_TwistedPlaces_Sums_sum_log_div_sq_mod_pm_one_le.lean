-- Prove2me | Theorems.hex_6c.hex_c8.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_sq_mod_pm_one_le
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_mod_pm_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:36:42.887045+00:00
-- url     : https://prove2.me/theorems/6cc8f2f2-c319-4b4e-a565-e19b416c113a
-- title:
--   Sums: sum log div sq mod pm one le
-- statement:
--   The Sums construction uses the sum log div sq mod pm one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L272-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L272-L324

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset

theorem Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_mod_pm_one_le (T : Finset ℕ) (M : ℕ) (Y : ℝ) (hY : 3 ≤ Y) (hYM : Y ≤ (M : ℝ) - 1) :
    ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l % M = 1 ∨ l % M = M - 1)), Real.log l / (l : ℝ) ^ 2 ≤
      2 * Real.log Y / Y ^ 2 + 2 * (Real.log Y + 2) / (Y * M) := by sorry
