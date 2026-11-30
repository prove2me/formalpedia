-- Prove2me | Theorems.hex_bc.hex_eb.Thm_cousin_semiprime_sigma_four
-- name    : cousin_semiprime_sigma_four
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:03.659292+00:00
-- url     : https://prove2.me/theorems/bceb39ff-0845-5917-a09f-11edc5d51c35
-- title:
--   The sum-of-divisors of a cousin semiprime is 0 modulo 4
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \Bigl(\sum_{d \mid n} d\Bigr) \equiv 0 \!\!\pmod 4 .$$
--
--   If $n = p(p+4)$ with distinct primes $p$, $p+4$ then, $\sigma$ being
--   multiplicative on the coprime pair,
--   $$\sigma(n) = (p+1)(p+5).$$
--   Both factors are even ($p$ is odd), so their product is divisible by $4$:
--   $$4 \mid (p+1)(p+5) \quad\Longrightarrow\quad \sigma(n) \equiv 0 \pmod 4 .$$
--   Examples: $\sigma(21) = 32 = 4 \cdot 8$, $\sigma(77) = 96 = 4 \cdot 24$,
--   $\sigma(221) = 252 = 4 \cdot 63$. (Contrast with the twin case, where
--   $\sigma(n) = (p+1)(p+3)$ is only guaranteed even — e.g. $\sigma(15) = 24$ is
--   divisible by $8$ here but the general even-gap statement is merely $2 \mid
--   \sigma(n)$.)
--
--   **Formalization.** Unpack; derive $p$ odd (as in `cousin_semiprime_mod_eight`);
--   build the coprimality `hc` via `Nat.Prime.coprime_iff_not_dvd`; compute
--   $\sigma(n) = (p+1)(p+5)$ by rewriting `Nat.Coprime.sum_divisors_mul`,
--   `Nat.Prime.divisors` twice, `Finset.sum_pair` twice, then `ring`; extract the
--   two evenness facts with `Nat.dvd_of_mod_eq_zero`, build $4 \mid (p+1)(p+5)$
--   explicitly from the quotients, and convert with `Nat.dvd_iff_mod_eq_zero`.
--
--   **Reuse.** Direct — no imports beyond the definitions; the $\sigma$-computation
--   mirrors `gap_semiprime_sum_divisors`. Pairs with
--   `cousin_semiprime_sum_two_squares` as the arithmetic of $\sigma$ vs. $n$.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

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

theorem cousin_semiprime_sigma_four (n : ℕ) (h : IsCousinSemiprime n) :
    (∑ d ∈ n.divisors, d) % 4 = 0 := by
  sorry
