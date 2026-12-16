-- Prove2me | Theorems.hex_b4.hex_ae.Thm_ABC_consecutive_prime_powers_base_bound
-- name    : ABC.consecutive_prime_powers_base_bound
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T08:28:19.175326+00:00
-- url     : https://prove2.me/theorems/b4ae210a-afd7-5d5f-82db-bc6368547ef8
-- title:
--   Consecutive prime powers: only finitely many bases
-- statement:
--   Only finitely many bases b > 1 are of the form b = (a^m + 1)^(1/n), i.e. admit a solution of a^m + 1 = b^n in integers with a > 1 and m, n >= 2. This is the base-bounded half of the consecutive prime powers problem and follows from the abc conjecture; the exponent comparison gives b < K^6 for the abc constant K at eps = 1/10.
-- source:
--   T. N. Shorey and R. Tijdeman, Exponential Diophantine Equations (1986), ch. 12; abc-based Fermat-Catalan heuristics.

import Mathlib

set_option autoImplicit false

namespace ABC

/-- Only finitely many bases admit `a^m + 1 = b^n` with `a > 1` and `m, n ≥ 2`.

This is the part of the consecutive-prime-powers finiteness that follows from abc: for a
solution, abc applied to the coprime triple `(a^m, 1, b^n)` gives `b^n < K (ab)^{1+1/10}`,
while `a^m < b^n` gives `a ≤ b^{n/m}`; the exponent `n - (1+1/10)(1+n/m)` is at least `1/6`
for every admissible pair `(m,n) ≠ (2,2)` (and `(2,2)` is impossible since `a^2 + 1 = b^2`
has no solutions), so `b < K^6`. -/
theorem consecutive_prime_powers_base_bound :
    {b : ℕ | 1 < b ∧ ∃ a m n : ℕ, 1 < a ∧ 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite := by
  sorry

end ABC
