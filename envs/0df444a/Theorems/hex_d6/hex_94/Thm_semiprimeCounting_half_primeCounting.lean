-- Prove2me | Theorems.hex_d6.hex_94.Thm_semiprimeCounting_half_primeCounting
-- name    : semiprimeCounting_half_primeCounting
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:47.573691+00:00
-- url     : https://prove2.me/theorems/d6944171-72e4-5c72-9566-e40e8d2401b6
-- title:
--   primeCounting(n/2) is at most semiprimeCounting(n)
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\pi\bigl(\lfloor n/2 \rfloor\bigr) \;\le\; \pi_2(n).$$
--
--   Every prime $p \le n/2$ yields an even semiprime $2p \le n$, and distinct
--   primes yield distinct semiprimes; hence there are at least as many semiprimes
--   $\le n$ as primes $\le n/2$:
--   $$\pi(n/2) \le \pi_2(n).$$
--   This pins $\pi_2$ from below by a function that itself tends to infinity, and
--   is the workhorse of `semiprimeCounting_tendsto`. Examples: $n = 10$ gives
--   $\pi(5) = 3 \le \pi_2(10) = 4$; $n = 100$ gives $\pi(50) = 15 \le \pi_2(100)
--   = 34$.
--
--   **Formalization.** Rewrite the goal with `← semiprimeCounting_even n`
--   (imported) to compare the even-semiprime filter with $\pi_2$'s filter;
--   `simp only [semiprimeCounting]` unfolds the right-hand side; then
--   `Finset.card_le_card` with inclusion of filters — every $x < n+1$ with
--   $\Omega(x) = 2 \land 2 \mid x$ satisfies $\Omega(x) = 2$, so membership
--   survives dropping the parity conjunct (`Finset.mem_filter` on both sides).
--
--   **Reuse.** A reduction through `semiprimeCounting_even`. It is the monotone
--   majorant used by `semiprimeCounting_tendsto` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definition `semiprimeCounting` (p2m:definition/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a), mirroring `Nat.primeCounting`. Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors); https://oeis.org/A066263

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_5f.hex_49.Thm_semiprimeCounting_even

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_5f.hex_49.Thm_semiprimeCounting_even

theorem semiprimeCounting_half_primeCounting (n : ℕ) :
    Nat.primeCounting (n / 2) ≤ semiprimeCounting n := by
  sorry
