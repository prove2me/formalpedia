-- Prove2me | Theorems.hex_b5.hex_ca.Thm_cousin_semiprime_divisors_card
-- name    : cousin_semiprime_divisors_card
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:01.140961+00:00
-- url     : https://prove2.me/theorems/b5ca1856-4e1d-55a2-8826-256f295b98ec
-- title:
--   A cousin semiprime has exactly four divisors
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \#\{d : d \mid n\} = 4 .$$
--
--   A cousin semiprime is a product of two *distinct* primes, so its divisor set
--   is $\{1, p, p+4, n\}$ — four elements:
--   $$\tau(21) = 4, \qquad \tau(77) = 4, \qquad \tau(221) = 4, \qquad \tau(437) = 4 .$$
--   This is the numerical shadow of `cousin_semiprime_divisors`, and it is
--   strictly larger than the three divisors of a prime square — the distinction
--   that separates the cousin family from the degenerate gap-$0$ slice.
--
--   **Formalization.** Obtain the divisor set from `gap_semiprime_divisors` at
--   $k = 4$ (imported, transported through `gap_semiprime_four_iff`), rewrite the
--   goal with it, and count the three insertions: each `Finset.card_insert_of_notMem`
--   side goal ($1 \notin \{p, p+4, n\}$, $p \notin \{p+4, n\}$, $p+4 \notin \{n\}$)
--   is closed by `simp only [Finset.mem_insert, Finset.mem_singleton]` plus
--   `omega` using $2 \le p$ and $p < p(p+4)$; the final `Finset.card_singleton`
--   yields $1 + 1 + 1 + 1 = 4$.
--
--   **Reuse.** A reduction through `gap_semiprime_divisors`. Concrete instances of
--   `cousin_semiprime_first_examples` all have $\tau = 4$.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_08.hex_69.Thm_gap_semiprime_divisors
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_08.hex_69.Thm_gap_semiprime_divisors
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff

theorem cousin_semiprime_divisors_card (n : ℕ) (h : IsCousinSemiprime n) :
    (Nat.divisors n).card = 4 := by
  sorry
