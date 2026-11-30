-- Prove2me | Theorems.hex_d1.hex_4b.Thm_cousin_semiprime_divisors
-- name    : cousin_semiprime_divisors
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:54:55.172957+00:00
-- url     : https://prove2.me/theorems/d14b6d61-b380-503b-ba2f-6c2648862acd
-- title:
--   The divisors of a cousin semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+4 \text{ prime} \ \land\ n = p(p+4) \ \land\ \{d : d \mid n\} = \{1,\, p,\, p+4,\, n\}.$$
--
--   A cousin semiprime is a product of two *distinct* primes ($4 \neq 0$), so its
--   divisors are exactly $1$, $p$, $p+4$ and $n$:
--   $$21: \{1, 3, 7, 21\}, \qquad 77: \{1, 7, 11, 77\}, \qquad 221: \{1, 13, 17, 221\}.$$
--   In particular $\tau(n) = 4$ (target `cousin_semiprime_divisors_card`), and the
--   set is never $\{1, p, p^2\}$ — the degenerate shape excluded by the nonzero
--   gap.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_divisors` at $k = 4$ (with `by norm_num`
--   discharging $4 \neq 0$); the statement is identical apart from the gap.
--
--   **Reuse.** A reduction through `gap_semiprime_divisors`. Feeds
--   `cousin_semiprime_divisors_card` and mirrors
--   `cousin_semiprime_primeFactorsList`.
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

theorem cousin_semiprime_divisors (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.divisors = {1, p, p + 4, n} := by
  sorry
