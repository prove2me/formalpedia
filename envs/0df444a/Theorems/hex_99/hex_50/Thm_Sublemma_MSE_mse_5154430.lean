-- Prove2me | Theorems.hex_99.hex_50.Thm_Sublemma_MSE_mse_5154430
-- name    : Sublemma.MSE.mse_5154430
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:41.191215+00:00
-- url     : https://prove2.me/theorems/9950ca06-b0a4-5e7c-b2b1-9f1ac4a09f37
-- title:
--   A prime in (n², n² + ⌊(n+1)/2⌋] for every n ≠ 5?
-- statement:
--   # A prime in (n², n² + ⌊(n+1)/2⌋] for every n ≠ 5?
--
--   Source: https://math.stackexchange.com/questions/5154430
--
--   For `n ≥ 1` let `I_n = (n², n² + ⌊(n+1)/2⌋]`. The interval `I_5 = (25, 28]` contains no prime,
--   and `n = 5` appears to be the only exception up to `n = 10^6` (OEIS A402211 counts the primes
--   in `I_n`). The question asks whether `n = 5` is the only exception.
--
--   Formalization notes:
--   * `main` states that `n = 5` is the only exception: every `n ≥ 1` with `n ≠ 5` has a prime
--     `p` with `n² < p ≤ n² + ⌊(n+1)/2⌋`, where `(n + 1) / 2` is floor division in `ℕ`.
-- source:
--   https://math.stackexchange.com/questions/5154430

import Mathlib

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_5154430 : ∀ n : ℕ, 1 ≤ n → n ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2 := by sorry
end Sublemma.MSE
