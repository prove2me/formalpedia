-- Prove2me | Theorems.hex_92.hex_95.Thm_LefebvreLemmas_nt_pow_four_add_four_pow_not_prime
-- name    : LefebvreLemmas.nt_pow_four_add_four_pow_not_prime
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:51.667252+00:00
-- url     : https://prove2.me/theorems/929552c5-b5c1-5079-8cac-949c7230fe70
-- title:
--   Pow four add four pow not prime
-- statement:
--   For every integer $n > 1$, the number $n^4 + 4^n$ is not prime.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (consequence of the Sophie Germain identity a^4 + 4b^4 = (a^2 + 2b^2 + 2ab)(a^2 + 2b^2 - 2ab))

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`n⁴ + 4ⁿ` is composite for `n > 1`.** For every natural number `n > 1`, `n ^ 4 + 4 ^ n` is not prime: for even `n` it is even, and for odd `n = 2k + 1` the Sophie Germain identity `a⁴ + 4b⁴ = (a² + 2b² + 2ab)(a² + 2b² - 2ab)` with `b = 2ᵏ` factors it. -/
theorem nt_pow_four_add_four_pow_not_prime (n : ℕ) (hn : 1 < n) : ¬ (n ^ 4 + 4 ^ n).Prime := by
  sorry

end LefebvreLemmas
