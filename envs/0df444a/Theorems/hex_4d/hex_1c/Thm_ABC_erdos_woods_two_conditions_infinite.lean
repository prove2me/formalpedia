-- Prove2me | Theorems.hex_4d.hex_1c.Thm_ABC_erdos_woods_two_conditions_infinite
-- name    : ABC.erdos_woods_two_conditions_infinite
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:47:47.193585+00:00
-- url     : https://prove2.me/theorems/4d1c8c1e-963e-555c-9374-6b2bff803384
-- title:
--   Erdos-Woods: k = 2 fails infinitely often, with unbounded start
-- statement:
--   For every bound M there exist a >= M and d >= 1 such that a and a + d have exactly the same prime divisors while a + 1 and a + d + 1 have exactly the same prime divisors. The witnesses are explicit: given m >= 2, put a = 2^m - 2 and d = a(a+1). Then a + d = a(a+2) = (2^m - 2)2^m and a + d + 1 = (a+1)^2 = (2^m - 1)^2; because a is even, the prime divisors of a(a+2) coincide with those of a, and the prime divisors of a square coincide with those of its base. Hence the failure of k = 2 is infinite and occurs for arbitrarily large starting points, not only for small ones.
-- source:
--   Explicit family a = 2^m - 2, d = a(a+1); cf. P. Erdos (quoted in Subburam-Thangadurai, Proc. Indian Acad. Sci. 125 (2015) 139-147) and P. Langevin (1993).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **Two conditions fail for infinitely many, arbitrarily large starting points.**

For every `M` there are `a ≥ M` and `d ≥ 1` such that `a` and `a + d` have the same prime
divisors and `a + 1` and `a + d + 1` have the same prime divisors. The family is explicit:
take `a = 2^m - 2` and `d = a (a + 1)` for `m ≥ 2`. Then

  `a + d = a (a + 2) = (2^m - 2) 2^m`,  `a + d + 1 = (a + 1)^2 = (2^m - 1)^2`,

and since `a` is even, the prime divisors of `a (a + 2) = a · 2^m` are exactly those of `a`; the
prime divisors of a square `(a+1)^2` are exactly those of `a+1`.

Consequently `k = 2` is not a "small numbers" accident: the failure set is infinite with `a`
unbounded. Since for each fixed `a` only finitely many gaps occur
(`ABC.erdos_woods_fixed_a_finite`), the `k = 2` failure set is finite on every row and on every
column while being infinite overall — so no row-wise or column-wise finiteness can bound the run
length `k`, and the content of Erdős–Woods is exactly a uniform-in-`a` statement about the
remaining range, together with Langevin's ineffective constant `C` (assuming abc, `k = 3`
suffices for `a > C`). -/
theorem erdos_woods_two_conditions_infinite :
    ∀ M : ℕ, ∃ a d : ℕ, M ≤ a ∧ 1 ≤ d ∧
      ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ)) := by
  sorry

end ABC
