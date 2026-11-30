-- Prove2me | Theorems.hex_7e.hex_96.Thm_gap_semiprime_not_prime
-- name    : gap_semiprime_not_prime
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:41.402827+00:00
-- url     : https://prove2.me/theorems/7e969a47-b9db-5772-ab57-2bc11ec418d2
-- title:
--   A gap semiprime is never prime
-- statement:
--   For every $k, n \in \mathbb{N}$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \lnot\, n \text{ prime},$$
--   i.e. a gap semiprime $n = p(p+k)$ is never a prime number.
--
--   A product of two primes with the lower factor $p \geq 2$ is never prime: if
--   $p = 1$ we would contradict primality of $p$, so $p \geq 2$ and $n = p \cdot
--   (p+k) \geq 2$ exhibits a nontrivial factorization of $n$ into factors both
--   different from $n$ (the second factor $p + k \geq p \geq 2$, and $p < n$
--   because $n = p(p+k) \geq 2p > p$). This is the content of the library lemma
--   `Nat.not_prime_mul`, which requires precisely a divisor different from $1$ and
--   a second factor different from $1$ and from the product. The point of the
--   target is that no hypothesis on the gap $k$ is needed — even the degenerate
--   $k = 0$ case $n = p^2$ is composite.
--
--   **Formalization.** Unpack to $n = p(p+k)$; `Nat.Prime.two_le` gives $2 \le p$,
--   which supplies the arithmetic side condition `p ≠ 1`-style fact needed by
--   `Nat.not_prime_mul` (closed by `omega` once $2 \le p$ is in context).
--
--   **Reuse.** Direct — no imports beyond the definitions. Specializes to
--   `cousin_semiprime_not_prime` via `gap_semiprime_four_iff`; pairs with
--   `gap_semiprime_semiprime`, which identifies the exact shape of $n$.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem gap_semiprime_not_prime (k n : ℕ) (h : IsGapSemiprime k n) : ¬n.Prime := by
  sorry
