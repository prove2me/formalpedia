-- Prove2me | Theorems.hex_99.hex_ba.Thm_ABC_erdos_woods_one_condition_infinite
-- name    : ABC.erdos_woods_one_condition_infinite
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:40:04.448704+00:00
-- url     : https://prove2.me/theorems/99baaace-e0ca-5297-ae62-b19fb6823d8a
-- title:
--   Erdos-Woods: one radical equality leaves the gap free
-- statement:
--   For every starting point a >= 2 there are infinitely many gaps d >= 1 such that a and a + d have exactly the same set of prime divisors. Explicitly, d = a^(m+2) - a gives a + d = a^(m+2), and raising to a positive power does not change the set of prime divisors. Hence a single radical equality never constrains the gap, which is why the radical form of the Erdos-Woods conjecture needs at least two consecutive conditions.
-- source:
--   P. Erdos and J. H. van Lint / Erdos-Woods (1981); standard radical bookkeeping (the prime support is invariant under taking powers).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **One condition is vacuous.** For every starting point `a ≥ 2` there are infinitely many gaps
`d ≥ 1` with `rad a = rad (a + d)`.

The witness family is `d = a^(m+1) - a`, i.e. `a + d = a^(m+1)`: raising to a power does not
change the set of prime divisors, so a single radical equality never constrains the gap. This is
the reason the Erdős–Woods conjecture needs `k ≥ 2` conditions, and it is exactly the dichotomy
that makes the fixed-`a` analysis worth doing: one condition is empty, two conditions are already
finite (`ABC.erdos_woods_fixed_a_finite`). -/
theorem erdos_woods_one_condition_infinite (a : ℕ) (ha : 2 ≤ a) :
    {d : ℕ | 1 ≤ d ∧ ∀ p : ℕ, Nat.Prime p → (p ∣ a ↔ p ∣ a + d)}.Infinite := by
  sorry

end ABC
