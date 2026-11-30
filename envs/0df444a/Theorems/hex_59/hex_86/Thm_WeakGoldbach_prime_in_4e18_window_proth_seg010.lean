-- Prove2me | Theorems.hex_59.hex_86.Thm_WeakGoldbach_prime_in_4e18_window_proth_seg010
-- name    : WeakGoldbach.prime_in_4e18_window_proth_seg010
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-09T00:13:06.426432+00:00
-- url     : https://prove2.me/theorems/5986c0d0-5610-43de-961e-2429d551c522
-- title:
--   Prime in every window $(x,x+4\cdot10^{18})$: Proth ladder segment 10 of 782
-- statement:
--   For every natural number $x$ with
--
--   $$
--   1150899098032719146254337\le x< 1278776331328617233514497,
--   $$
--
--   there exists a prime $p$ with $x<p<x+4\cdot 10^{18}$.
--
--   Role: this is segment $10$ of $782$ consecutive segments covering $4\cdot10^{18}\le x\le 10^{26}$, the finite verification behind the parent node `WeakGoldbach.prime_in_4e18_window_4e18_to_1e26` (a prime in every window $(x,x+4\cdot10^{18})$ for $4\cdot10^{18}\le x\le10^{26}$). The segments meet end to end: segment $k$'s upper endpoint is segment $k+1$'s lower endpoint, the first lower endpoint is at most $4\cdot10^{18}$ and the last upper endpoint exceeds $10^{26}$. Both endpoints are primes of the form $k\cdot 2^{44}+1$ from a ladder of such primes with consecutive differences below $4\cdot10^{18}$.
--
--   **Formalization Note** The segment endpoints are the exact ladder primes produced by the certificate; the statement is unconditional and finite (it concerns only primes below $1278780331328617233514497$).
-- source:
--   H. A. Helfgott and D. J. Platt, Numerical verification of the ternary Goldbach conjecture up to 8.875e30, arXiv:1305.3062v2, https://arxiv.org/abs/1305.3062, Section 4 (the prime ladder with consecutive gaps below 4e18, the source cited by the parent node); primality by Proth's theorem (F. Proth, Comptes rendus 87 (1878), p. 926). Finite verification of the range 4e18 <= x <= 1e26, ladder certificate segment 10 of 782

import Mathlib.Data.Nat.Prime.Defs

namespace WeakGoldbach

theorem prime_in_4e18_window_proth_seg010 (x : ℕ)
    (hxl : 1150899098032719146254337 ≤ x) (hx : x < 1278776331328617233514497) :
    ∃ p : ℕ, x < p ∧ p < x + 4 * 10 ^ 18 ∧ Nat.Prime p := by sorry

end WeakGoldbach
