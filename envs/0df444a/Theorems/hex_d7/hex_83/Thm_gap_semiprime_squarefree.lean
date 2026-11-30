-- Prove2me | Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree
-- name    : gap_semiprime_squarefree
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:00.437723+00:00
-- url     : https://prove2.me/theorems/d7837ed6-ba45-43ce-a124-d9d263036f7a
-- title:
--   A gap semiprime is squarefree
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \mathrm{Squarefree}(n),$$
--   i.e. no prime square divides $n = p(p+k)$.
--
--   For $k \neq 0$ the primes $p$ and $p+k$ are distinct and each occurs to the
--   first power, so $q^2 \mid n$ has no solution with $q$ prime; a positive
--   integer all of whose prime exponents are $1$ is squarefree. (For $k = 0$,
--   $n = p^2$ and $p^2 \mid n$, so the hypothesis is necessary.) Examples: $15$,
--   $21$, $35$, $77$ are all squarefree.
--
--   **Formalization.** Rebuild `hc : p.Coprime (p + k)` from
--   `Nat.Prime.coprime_iff_not_dvd` (branches via `Nat.dvd_prime` and `hk`), then
--   apply `Nat.squarefree_mul hc`, which reduces squarefreeness of a product to
--   squarefreeness of each factor; both are `hp.squarefree` and `hq.squarefree`.
--
--   **Reuse.** Direct — no imports beyond the definitions. This lemma is the engine
--   behind `gap_semiprime_not_perfect_power` and `gap_semiprime_not_square`
--   (wave 2), and its $k = 4$ instance is `cousin_semiprime_squarefree`.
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

theorem gap_semiprime_squarefree (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    Squarefree n := by
  sorry
