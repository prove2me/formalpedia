-- Prove2me | Theorems.hex_99.hex_25.Thm_GlobalTheory_T_sum_prime_log_div_le
-- name    : GlobalTheory.T.sum_prime_log_div_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:01.864885+00:00
-- url     : https://prove2.me/theorems/9925acd9-c0d8-4395-8b43-cf9b3d76d246
-- title:
--   T: sum prime log div le
-- statement:
--   The T construction uses the sum prime log div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumPrimeLogDivLeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumPrimeLogDivLeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLe
import Mathlib
import Definitions.hex_19.hex_26.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_prime_log_div_le : ∀ x : ℝ, 1 ≤ x → ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + Real.log 4 := by sorry
