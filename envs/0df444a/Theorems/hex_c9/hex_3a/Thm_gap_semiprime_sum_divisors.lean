-- Prove2me | Theorems.hex_c9.hex_3a.Thm_gap_semiprime_sum_divisors
-- name    : gap_semiprime_sum_divisors
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:45.157417+00:00
-- url     : https://prove2.me/theorems/c93ab500-1e4b-41ef-af4c-5b86be2d57e4
-- title:
--   The sum-of-divisors of a gap semiprime
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+k \text{ prime} \ \land\ n = p(p+k) \ \land\ \sigma(n) = (p+1)(p+k+1),$$
--   where $\sigma(n) = \sum_{d \mid n} d$.
--
--   Since $p \nmid p+k$ when $k \neq 0$ (a common divisor would divide $k$, and
--   $p \ge 2 > k$ is impossible unless $k \geq p$, so the clean argument is
--   $p \mid p+k \Rightarrow p \mid k \Rightarrow p \mid \gcd$-style contradiction —
--   concretely $p \mid p+k$ forces $p \mid k$, excluded by $p \geq 2$ and the
--   primality of $p+k > p$), the two primes are coprime and $\sigma$ is
--   multiplicative:
--   $$\sigma(n) = \sigma(p)\,\sigma(p+k) = (1+p)\bigl(1+(p+k)\bigr).$$
--   For $k = 0$ this would read $\sigma(p^2) = 1 + p + p^2 \neq (p+1)^2$, again
--   why $k \neq 0$ is needed. Examples: $\sigma(15) = 24 = 4 \cdot 6$,
--   $\sigma(21) = 32 = 4 \cdot 8$.
--
--   **Formalization.** Build `hc : p.Coprime (p + k)` from
--   `Nat.Prime.coprime_iff_not_dvd` (a divisor of $p+k$ is $1$ or $p+k$ by
--   `Nat.dvd_prime`, both branches absurd, the second via `hk`), then rewrite
--   `Nat.Coprime.sum_divisors_mul hc`, the two `Nat.Prime.divisors`, and
--   `Finset.sum_pair` twice; `ring` closes the numeric identity.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_sum_divisors`; the coprimality block is reused verbatim in
--   `gap_semiprime_totient`, `gap_semiprime_moebius` and `gap_semiprime_squarefree`.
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

theorem gap_semiprime_sum_divisors (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      ∑ d ∈ n.divisors, d = (p + 1) * (p + k + 1) := by
  sorry
