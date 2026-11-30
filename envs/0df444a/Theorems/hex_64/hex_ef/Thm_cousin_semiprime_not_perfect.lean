-- Prove2me | Theorems.hex_64.hex_ef.Thm_cousin_semiprime_not_perfect
-- name    : cousin_semiprime_not_perfect
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T22:40:07.533053+00:00
-- url     : https://prove2.me/theorems/64ef0cb4-446f-454a-aa40-0a8b1f9d4390
-- title:
--   A cousin semiprime is never a perfect number
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \lnot\, \mathrm{Perfect}(n),$$
--   i.e. $n$ never equals the sum of its proper divisors.
--
--   Perfect numbers are $6, 28, 496, 8128, \dots$; a cousin semiprime is
--   $\ge 21$ and $21 \ne 28$ (and no cousin semiprime equals any perfect number:
--   the only perfect number that is a *gap* semiprime is $6 = 2 \cdot 3$, of gap
--   $1$). Concretely, $\sigma(21) = 32 \ne 42 = 2 \cdot 21$ and
--   $\sigma(77) = 96 \ne 154$.
--
--   **Formalization.** Establish $21 \le n$ from `cousin_semiprime_ge_21`
--   (wave 1, imported), which rules out $n = 6$; then apply the gap-level
--   `gap_semiprime_not_perfect` (imported) transported through
--   `gap_semiprime_four_iff`, with the side condition $n \neq 6$ closed by `omega`
--   from $21 \le n$.
--
--   **Reuse.** A two-step reduction through `cousin_semiprime_ge_21` and
--   `gap_semiprime_not_perfect` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a5.hex_6c.Thm_gap_semiprime_not_perfect

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a5.hex_6c.Thm_gap_semiprime_not_perfect

theorem cousin_semiprime_not_perfect (n : ℕ) (h : IsCousinSemiprime n) :
    ¬Nat.Perfect n := by
  sorry
