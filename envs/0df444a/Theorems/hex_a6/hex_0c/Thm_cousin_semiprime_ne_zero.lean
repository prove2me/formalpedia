-- Prove2me | Theorems.hex_a6.hex_0c.Thm_cousin_semiprime_ne_zero
-- name    : cousin_semiprime_ne_zero
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T22:39:27.673588+00:00
-- url     : https://prove2.me/theorems/a60c1881-181c-558e-a1cc-9816c894100e
-- title:
--   A cousin semiprime is nonzero
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; n \neq 0 .$$
--
--   Every cousin semiprime is at least $21$ (`cousin_semiprime_ge_21`), hence
--   positive and in particular nonzero. The target records positivity in the
--   hypothesis-free form the platform's `Nat.mem_primeFactors`-style lemmas and
--   downstream divisibility arguments expect (they all carry an $n \neq 0$
--   conjunct).
--
--   **Formalization.** Import `cousin_semiprime_ge_21`, obtain $21 \le n$, and
--   close $n \neq 0$ with `omega`.
--
--   **Reuse.** A reduction through `cousin_semiprime_ge_21`. Small but enabling:
--   it supplies the $n \neq 0$ side condition for divisor and totient lemmas.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21

theorem cousin_semiprime_ne_zero (n : ℕ) (h : IsCousinSemiprime n) : n ≠ 0 := by
  sorry
