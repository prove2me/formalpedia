-- Prove2me | Theorems.hex_92.hex_d0.Thm_gap_semiprime_mod_four
-- name    : gap_semiprime_mod_four
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:57.412965+00:00
-- url     : https://prove2.me/theorems/92d077c2-67c6-4113-abc2-6d2af6c3ec7e
-- title:
--   Even-gap semiprimes are 1 mod 4 exactly when the gap is 0 mod 4
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k$ even and $k > 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \bigl(n \equiv 1 \!\!\pmod 4 \iff k \equiv 0 \!\!\pmod 4\bigr).$$
--
--   With $k$ even and positive both primes $p$, $p+k$ are odd, so $n = p(p+k)$ is
--   a product of two odd numbers and $n \bmod 4 \in \{1, 3\}$. Writing
--   $p \bmod 4 \in \{1,3\}$ and $k \bmod 4 \in \{0,2\}$:
--
--   | $p \bmod 4$ | $k \bmod 4$ | $(p+k) \bmod 4$ | $n \bmod 4$ |
--   |---|---|---|---|
--   | 1 | 0 | 1 | 1 |
--   | 1 | 2 | 3 | 3 |
--   | 3 | 0 | 3 | 3 |
--   | 3 | 2 | 1 | 1 |
--
--   So $n \equiv 1 \pmod 4$ exactly when $p$ and $p+k$ lie in the *same* class,
--   i.e. when the gap $k$ is a multiple of $4$. Examples: $k = 2$ (twin) gives
--   $n = 15, 35, 143 \equiv 3 \pmod 4$; $k = 4$ (cousin) gives $n = 21, 77, 221
--   \equiv 1 \pmod 4$.
--
--   **Formalization.** Unpack; derive $p$ odd (splitting `Nat.Prime.eq_two_or_odd`
--   and killing $p = 2$ by evenness of $k$); enumerate $p \bmod 4 \in \{1,3\}$
--   and $k \bmod 4 \in \{0,2\}$ with `omega`, `rcases` the four combinations, and
--   in each compute $(p+k) \bmod 4$ by `omega`, then rewrite `Nat.mul_mod` with the
--   three residues and close by `decide`.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ slice
--   specializes to the mod-4 shadow of `cousin_semiprime_mod_eight`; pairs with
--   `gap_semiprime_ge_even` as the arithmetic of even gaps.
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

theorem gap_semiprime_mod_four (k n : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (h : IsGapSemiprime k n) : n % 4 = 1 ↔ k % 4 = 0 := by
  sorry
