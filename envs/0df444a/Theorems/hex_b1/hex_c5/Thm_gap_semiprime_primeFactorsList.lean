-- Prove2me | Theorems.hex_b1.hex_c5.Thm_gap_semiprime_primeFactorsList
-- name    : gap_semiprime_primeFactorsList
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:51.586341+00:00
-- url     : https://prove2.me/theorems/b1c550c0-a711-4e3d-8bd7-06a588bedb9d
-- title:
--   The prime factor list of a gap semiprime
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+k \text{ prime} \ \land\ n = p(p+k) \ \land\ \mathrm{primeFactorsList}(n) = [p,\ p+k],$$
--   i.e. the canonical (sorted) prime factorization of $n$ is exactly the two
--   primes in increasing order.
--
--   Since $p$ and $p+k$ are distinct primes ($k \neq 0$) and $p < p+k$, the sorted
--   list of prime factors of $n = p(p+k)$ is $[p, p+k]$. Examples:
--   `primeFactorsList 15 = [3, 5]`, `primeFactorsList 21 = [3, 7]`,
--   `primeFactorsList 77 = [7, 11]`. This is the list-level counterpart of
--   `gap_semiprime_divisors` and of `Nat.IsSemiprime`, which only records the
--   *number* of factors.
--
--   **Formalization.** Rebuild the coprimality `hc` (as in
--   `gap_semiprime_sum_divisors`); `Nat.perm_primeFactorsList_mul_of_coprime hc`
--   gives a permutation of the concatenated lists, which is simplified with
--   `Nat.primeFactorsList_prime` on both factors and `simp only [List.cons_append,
--   List.nil_append]`; the result is converted into an equality by
--   `List.Perm.eq_of_sortedLE` against `Nat.primeFactorsList_sorted`, with the
--   sortedness side goal closed by `simp [List.sortedLE_iff_pairwise]`.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_primeFactorsList`.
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

theorem gap_semiprime_primeFactorsList (k n : ℕ) (hk : k ≠ 0)
    (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      n.primeFactorsList = [p, p + k] := by
  sorry
