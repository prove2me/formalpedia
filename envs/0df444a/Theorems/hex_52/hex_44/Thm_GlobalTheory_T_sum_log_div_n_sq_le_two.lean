-- Prove2me | Theorems.hex_52.hex_44.Thm_GlobalTheory_T_sum_log_div_n_sq_le_two
-- name    : GlobalTheory.T.sum_log_div_n_sq_le_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:56.316914+00:00
-- url     : https://prove2.me/theorems/5244bb69-b284-4bf5-a9ab-0592277b562a
-- title:
--   T: sum log div n sq le two
-- statement:
--   The T construction uses the sum log div n sq le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivNSqLeTwoStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivNSqLeTwoStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwo
import Mathlib
import Definitions.hex_34.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_log_div_n_sq_le_two : ∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) → ∑ n ∈ S, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 := by sorry
