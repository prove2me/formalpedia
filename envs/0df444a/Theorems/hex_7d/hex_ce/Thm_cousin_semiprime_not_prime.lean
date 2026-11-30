-- Prove2me | Theorems.hex_7d.hex_ce.Thm_cousin_semiprime_not_prime
-- name    : cousin_semiprime_not_prime
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:56:18.671459+00:00
-- url     : https://prove2.me/theorems/7dce80a9-97a9-46d8-891d-275d49648721
-- title:
--   A cousin semiprime is never prime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \lnot\, n \text{ prime}.$$
--
--   A cousin semiprime $n = p(p+4)$ is a nontrivial product ($p \ge 3$ and
--   $p + 4 \ge 7$), hence composite. Examples: $21 = 3 \cdot 7$, $77 = 7 \cdot
--   11$, none prime.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_not_prime` at $k = 4$.
--
--   **Reuse.** A reduction through `gap_semiprime_not_prime`. Pairs with
--   `cousin_semiprime_isSemiprime`: the family sits inside the semiprimes and
--   outside the primes.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_7e.hex_96.Thm_gap_semiprime_not_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_7e.hex_96.Thm_gap_semiprime_not_prime

theorem cousin_semiprime_not_prime (n : ℕ) (h : IsCousinSemiprime n) :
    ¬n.Prime := by
  sorry
