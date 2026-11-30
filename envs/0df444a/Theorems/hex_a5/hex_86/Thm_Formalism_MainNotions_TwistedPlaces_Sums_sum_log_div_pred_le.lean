-- Prove2me | Theorems.hex_a5.hex_86.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_pred_le
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_pred_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:36:14.972899+00:00
-- url     : https://prove2.me/theorems/a586d179-06c5-57c0-be96-413091e23acb
-- title:
--   Sums: sum log div pred le
-- statement:
--   The Sums construction uses the sum log div pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L62-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L62-L93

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

theorem Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_pred_le (T : Finset ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / ((l : ℝ) - 1) ≤ 2 * (1 + Real.log Y) ^ 2 := by sorry
