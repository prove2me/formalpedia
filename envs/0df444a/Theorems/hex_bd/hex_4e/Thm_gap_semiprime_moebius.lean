-- Prove2me | Theorems.hex_bd.hex_4e.Thm_gap_semiprime_moebius
-- name    : gap_semiprime_moebius
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:26.462707+00:00
-- url     : https://prove2.me/theorems/bd4e4be6-d971-5aeb-851c-2fca332e3a7d
-- title:
--   The Möbius function of a gap semiprime is 1
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \mu(n) = 1,$$
--   where $\mu = \texttt{ArithmeticFunction.moebius}$.
--
--   A gap semiprime with $k \neq 0$ is the product of two *distinct* primes, hence
--   squarefree with exactly two prime divisors, and the Möbius function of a
--   squarefree integer is $(-1)^{\omega(n)}$; here $\omega(n) = 2$ and therefore
--   $\mu(n) = (-1)^2 = 1$. Equivalently, by multiplicativity across the coprime
--   pair, $\mu(n) = \mu(p)\,\mu(p+k) = (-1)(-1) = 1$. Examples: $\mu(15) = 1$,
--   $\mu(21) = 1$, $\mu(77) = 1$. The value $1 \neq 0$ is in particular a
--   re-proof of `gap_semiprime_squarefree`.
--
--   **Formalization.** Rebuild the coprimality `hc` (as in
--   `gap_semiprime_sum_divisors`); multiplicativity is
--   `ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc`, and
--   `ArithmeticFunction.moebius_apply_prime` evaluates each factor at a prime;
--   `norm_num at h1` normalizes $(-1)\cdot(-1) = 1$ and `exact h1` finishes.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_moebius`; the value $\mu(n) = 1 \neq 0$ re-witnesses
--   `gap_semiprime_squarefree`.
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

theorem gap_semiprime_moebius (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ArithmeticFunction.moebius n = 1 := by
  sorry
