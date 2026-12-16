-- Prove2me | Theorems.hex_b5.hex_79.Thm_ABC_erdos_woods_finitely_many_exceptions
-- name    : ABC.erdos_woods_finitely_many_exceptions
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T08:28:18.555738+00:00
-- url     : https://prove2.me/theorems/b5797eba-3a0c-505c-9265-4b5cbcd10df8
-- title:
--   Erdos-Woods: finitely many exceptions for each fixed gap
-- statement:
--   Erdos-Woods with finitely many exceptions per gap. Fix a run length k >= 1. For every gap d >= 1 only finitely many a >= 1 satisfy: for all i < k and every prime p, p divides a+i if and only if p divides a+d+i. This is exactly the part of the Erdos-Woods conjecture that the abc conjecture yields; it does not assert that the exceptional set is empty, nor that the bound is uniform in d.
-- source:
--   Erdos-Woods conjecture (1981); P. Langevin, 'Peut-on dire la qualite d'un nombre?' (1993); S. S. Laishram and T. N. Shorey, arXiv:1612.05438, Thm. 9.1 (abc implies Erdos-Woods up to finitely many exceptions).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- Erdős–Woods, finitely many exceptions per gap.

Fix a run length `k ≥ 1`.  For every gap `d ≥ 1`, only finitely many `a ≥ 1` have the
property that `a + i` and `a + d + i` have exactly the same set of prime divisors for all
`i < k`.  This is the part of the Erdős–Woods conjecture that the abc conjecture does
provide: writing the abc triple for `i = 0` as `(x, y, x + y)` with `x = a/g`, `y = d/g`,
`g = gcd a d`, every prime of `x y (x+y)` divides `d`, so abc bounds `a` by an explicit
power of `d`.  Uniformity of the bound in `d` (which is what the conjecture itself asserts)
is *not* claimed here. -/
theorem erdos_woods_finitely_many_exceptions (k : ℕ) (hk : 1 ≤ k) :
    ∀ d : ℕ, 1 ≤ d →
      {a : ℕ | 1 ≤ a ∧ ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p →
        (p ∣ a + i ↔ p ∣ a + d + i)}.Finite := by
  sorry

end ABC
