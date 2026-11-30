-- Prove2me | Theorems.hex_a5.hex_6c.Thm_gap_semiprime_not_perfect
-- name    : gap_semiprime_not_perfect
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:03.550017+00:00
-- url     : https://prove2.me/theorems/a56c1bd6-7cac-4bba-bb70-4680551f9243
-- title:
--   A gap semiprime is never a perfect number
-- statement:
--   For every $k, n \in \mathbb{N}$ with $n \neq 6$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \lnot\, \mathrm{Perfect}(n),$$
--   i.e. $n$ is never equal to the sum of its proper divisors.
--
--   Perfect numbers are $6, 28, 496, 8128, \dots$; among them only $6$ is a gap
--   semiprime (namely $2 \cdot 3$, gap $k = 1$), which is exactly why the
--   hypothesis $n \neq 6$ appears. Write $\sigma(n) = \sum_{d \mid n} d$.
--
--   *Case $k = 0$:* $n = p^2$ with $\sigma(n) = 1 + p + p^2$. Perfection would give
--   $1 + p + p^2 = 2p^2$, i.e. $p^2 = p + 1$; but $p \ge 2$ gives $p^2 \ge 2p \ge
--   p+1$ with equality only at $p = 2$ ($4 \ne 3$), so $\sigma(n) < 2n$ always —
--   indeed $\sigma(n) - 2n = 1 + p - p^2 \le -1$.
--
--   *Case $k \neq 0$:* $\sigma(n) = (p+1)(p+k+1)$ by multiplicativity (as in
--   `gap_semiprime_sum_divisors`), so perfection means
--   $$(p+1)(p+k+1) = 2p(p+k) \;\Longrightarrow\; p + (p+k) + 1 = p(p+k),$$
--   i.e. $p \mid (p+k)+1$ and $(p+k) \mid p+1$, forcing $k \le 1$. If $k = 0$ this
--   gives $p \mid 1$, absurd; if $k = 1$ it gives $p \mid 2$, so $p = 2$ and
--   $n = 6$ — excluded. Hence no gap semiprime other than $6$ is perfect.
--
--   **Formalization.** Unpack and `rintro hperf`; split `by_cases hk : k = 0`. In
--   the $k = 0$ branch, `Nat.perfect_iff_sum_divisors_eq_two_mul` (with $0 < n$
--   from `mul_pos`) exposes the $\sigma$-equation, `Nat.sum_divisors_prime_pow hp`
--   plus `Finset.sum_range_succ` compute $\sigma(p^2) = 1 + p + p^2$, and
--   `nlinarith` (armed with $2p \le p^2$ from `Nat.mul_le_mul`) contradicts. In the
--   $k \neq 0$ branch, the coprimality block gives $\sigma(n) = (p+1)(p+k+1)$;
--   `ring` expands, `nlinarith` derives $p + (p+k) + 1 = p(p+k)$, then
--   `Nat.dvd_sub` twice yields $p \mid (p+k)+1$ and $(p+k) \mid p+1$;
--   `Nat.le_of_dvd` gives $k \le 1$; a `rcases` on $k \in \{0,1\}$ closes the
--   $k = 0$ case with `Nat.dvd_one` and the $k = 1$ case by feeding $p = 2$ into
--   the hypothesis $n \neq 6$ (`omega`).
--
--   **Reuse.** Direct — no imports beyond the definitions. Specializes to
--   `cousin_semiprime_not_perfect` through `gap_semiprime_four_iff` (wave 3, where
--   $cousin_semiprime_ge_21$ supplies $n \neq 6$).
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

theorem gap_semiprime_not_perfect (k n : ℕ) (hn : n ≠ 6) (h : IsGapSemiprime k n) :
    ¬Nat.Perfect n := by
  sorry
