-- Prove2me | Theorems.hex_ab.hex_12.Thm_gap_semiprime_totient
-- name    : gap_semiprime_totient
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:04.8699+00:00
-- url     : https://prove2.me/theorems/ab12609a-2ccd-5525-89ef-96b13bdff569
-- title:
--   Euler's totient of a gap semiprime
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+k \text{ prime} \ \land\ n = p(p+k) \ \land\ \varphi(n) = (p-1)(p+k-1),$$
--   where $\varphi = \texttt{Nat.totient}$.
--
--   $\varphi$ is multiplicative on coprime arguments, and $p \nmid p+k$ for
--   $k \neq 0$, so
--   $$\varphi(n) = \varphi(p)\,\varphi(p+k) = (p-1)\bigl((p+k)-1\bigr),$$
--   using $\varphi(q) = q-1$ for prime $q$. Examples: $\varphi(15) = 8 = 2 \cdot 4$,
--   $\varphi(21) = 12 = 2 \cdot 6$, $\varphi(77) = 60 = 6 \cdot 10$. The bound
--   $\varphi(n) = (p-1)(p+k-1) < n$ (with equality only in the degenerate case)
--   re-expresses the deficiency computed in `gap_semiprime_not_perfect`.
--
--   **Formalization.** Rebuild the coprimality `hc` exactly as in
--   `gap_semiprime_sum_divisors` (`Nat.Prime.coprime_iff_not_dvd` +
--   `Nat.dvd_prime` + `hk`), then rewrite `Nat.totient_mul hc`,
--   `Nat.totient_prime hp`, `Nat.totient_prime hq`; the goal is then an identity
--   in $p$ and $k$ that closes by defeq.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_totient`, a one-line reduction.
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

theorem gap_semiprime_totient (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      n.totient = (p - 1) * (p + k - 1) := by
  sorry
