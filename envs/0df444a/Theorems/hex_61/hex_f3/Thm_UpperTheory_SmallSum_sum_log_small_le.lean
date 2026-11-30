-- Prove2me | Theorems.hex_61.hex_f3.Thm_UpperTheory_SmallSum_sum_log_small_le
-- name    : UpperTheory.SmallSum.sum_log_small_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:21:23.794339+00:00
-- url     : https://prove2.me/theorems/61f3d599-6896-429d-8c79-7f6909fde250
-- title:
--   Small Sum: sum log small le
-- statement:
--   The Small Sum construction uses the sum log small le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L17-L39

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset

theorem UpperTheory.SmallSum.sum_log_small_le {Q : ℕ} (hQ : Q ≠ 0) (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l ≤ Real.log Q + 2 := by sorry
