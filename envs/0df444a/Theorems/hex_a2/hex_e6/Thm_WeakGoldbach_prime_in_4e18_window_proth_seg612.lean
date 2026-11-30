-- Prove2me | Theorems.hex_a2.hex_e6.Thm_WeakGoldbach_prime_in_4e18_window_proth_seg612
-- name    : WeakGoldbach.prime_in_4e18_window_proth_seg612
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-09T18:58:06.432901+00:00
-- url     : https://prove2.me/theorems/a2e6cede-388d-4667-a9a8-acdee9707318
-- title:
--   Prime in every window $(x,x+4\cdot10^{18})$: Proth ladder segment 612 of 782
-- statement:
--   For every natural number $x$ with
--
--   $$
--   78132993476122301266132993\le x< 78260870709383014981304321,
--   $$
--
--   there exists a prime $p$ with $x<p<x+4\cdot 10^{18}$.
--
--   Role: this is segment $612$ of $782$ consecutive segments covering $4\cdot10^{18}\le x\le 10^{26}$, the finite verification behind the parent node `WeakGoldbach.prime_in_4e18_window_4e18_to_1e26` (a prime in every window $(x,x+4\cdot10^{18})$ for $4\cdot10^{18}\le x\le10^{26}$). The segments meet end to end: segment $k$'s upper endpoint is segment $k+1$'s lower endpoint, the first lower endpoint is at most $4\cdot10^{18}$ and the last upper endpoint exceeds $10^{26}$. Both endpoints are primes of the form $k\cdot 2^{44}+1$ from a ladder of such primes with consecutive differences below $4\cdot10^{18}$.
--
--   **Formalization Note** The segment endpoints are the exact ladder primes produced by the certificate; the statement is unconditional and finite (it concerns only primes below $78260874709383014981304321$).
-- source:
--   H. A. Helfgott and D. J. Platt, Numerical verification of the ternary Goldbach conjecture up to 8.875e30, arXiv:1305.3062v2, https://arxiv.org/abs/1305.3062, Section 4 (the prime ladder with consecutive gaps below 4e18, the source cited by the parent node); primality by Proth's theorem (F. Proth, Comptes rendus 87 (1878), p. 926). Finite verification of the range 4e18 <= x <= 1e26, ladder certificate segment 612 of 782

import Mathlib.Data.Nat.Prime.Defs

namespace WeakGoldbach

theorem prime_in_4e18_window_proth_seg612 (x : ℕ)
    (hxl : 78132993476122301266132993 ≤ x) (hx : x < 78260870709383014981304321) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p := by sorry

end WeakGoldbach
