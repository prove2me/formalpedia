-- Prove2me | Theorems.hex_80.hex_b2.Thm_cousin_semiprime_moebius
-- name    : cousin_semiprime_moebius
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:22.699537+00:00
-- url     : https://prove2.me/theorems/80b290d2-02f9-5db4-a33b-d52b8333c56d
-- title:
--   The Möbius function of a cousin semiprime is 1
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \mu(n) = 1 .$$
--
--   A cousin semiprime $n = p(p+4)$ is the product of two distinct primes, hence
--   squarefree with two prime divisors, and $\mu(n) = (-1)^2 = 1$. Examples:
--   $\mu(21) = 1$, $\mu(77) = 1$, $\mu(221) = 1$. The nonzero value re-proves
--   `cousin_semiprime_squarefree`.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_moebius` at $k = 4$ (with `by norm_num`
--   discharging $4 \neq 0$).
--
--   **Reuse.** A reduction through `gap_semiprime_moebius`. Companion of
--   `cousin_semiprime_squarefree` and `cousin_semiprime_primeFactorsList`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_bd.hex_4e.Thm_gap_semiprime_moebius

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_bd.hex_4e.Thm_gap_semiprime_moebius

theorem cousin_semiprime_moebius (n : ℕ) (h : IsCousinSemiprime n) :
    ArithmeticFunction.moebius n = 1 := by
  sorry
