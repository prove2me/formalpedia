-- Prove2me | Theorems.hex_ad.hex_42.Thm_UpperTheory_SmallSum_sum_row_small_le
-- name    : UpperTheory.SmallSum.sum_row_small_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:46.080966+00:00
-- url     : https://prove2.me/theorems/ad427e48-f523-456b-ae18-33ceca647e27
-- title:
--   Small Sum: sum row small le
-- statement:
--   The Small Sum construction uses the sum row small le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L58-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L58-L110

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

theorem UpperTheory.SmallSum.sum_row_small_le {Q n : ℕ} {x C L fm b : ℝ} (hQ : Q ≠ 0) (hQn : Q ≤ n ^ 2) (hx : 1 ≤ x) (hC : 0 < C)
    (hn : (n : ℝ) ≤ x ^ C) (hL : (C + 3) ^ 2 * (1 + Real.log x) ^ 2 ≤ L) (hb : x ^ C * L ≤ b) (hfm : 1 ≤ fm)
    (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l * (C * fm * b * Real.log x + C * x ^ C * L ^ 2) ≤ 8 * C * fm * b * L ^ 2 := by sorry
