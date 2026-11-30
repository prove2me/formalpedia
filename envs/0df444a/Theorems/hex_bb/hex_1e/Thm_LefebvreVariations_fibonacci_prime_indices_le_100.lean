-- Prove2me | Theorems.hex_bb.hex_1e.Thm_LefebvreVariations_fibonacci_prime_indices_le_100
-- name    : LefebvreVariations.fibonacci_prime_indices_le_100
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:18:10.604803+00:00
-- url     : https://prove2.me/theorems/bb1e8820-0716-4866-b241-3fd5f90584b9
-- title:
--   Lefebvre's variations, No. 291 — on a theme by Fibonacci: the Fibonacci numbers F_n with n at most 100 are prime exactly for twelve indices from 3 to 83
-- statement:
--   For $0\le n\le 100$, the Fibonacci number $F_n$ is prime exactly for $n\in\{3,4,5,7,11,13,17,23,29,43,47,83\}$:
--   $$\{\,n\le 100 : F_n \text{ is prime}\,\}=\{3,4,5,7,11,13,17,23,29,43,47,83\}.$$
--
--   The Fibonacci prime conjecture asks whether there are infinitely many Fibonacci primes. For $n\ge 5$ a prime $F_n$ forces $n$ prime, so the check reduces to the composite and prime indices up to 100, the largest number involved being $F_{100}\approx 3.5\cdot 10^{20}$.
--
--   **Formalization Note** `Nat.fib` with $F_0=0$, $F_1=F_2=1$, $F_3=2$, $F_4=3$; the set is the parent's `{n | Nat.Prime (Nat.fib n)}` cut at $n\le 100$ and claimed equal to the explicit twelve-element set.
--
--   **Why this is a variation.** Variation of the open platform problem fibonacci_prime_conjecture (infinitely many Fibonacci primes). It is the parent's own set, played at the first finite size n <= 100 with its exact value. A partial result, finitely checkable by computation; no formal link to the infinitude question is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   The indices of Fibonacci primes 3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83, 131, 137, 359, ... are OEIS A001605 (cited from memory); the range n <= 100 was recomputed independently in python with a deterministic Miller-Rabin test. The statement follows the platform theorem fibonacci_prime_conjecture.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem fibonacci_prime_indices_le_100 :
    {n : ℕ | n ≤ 100 ∧ Nat.Prime (Nat.fib n)} =
      {3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} := by sorry
end LefebvreVariations
