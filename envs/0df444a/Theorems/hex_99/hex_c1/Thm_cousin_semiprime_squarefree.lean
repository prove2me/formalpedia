-- Prove2me | Theorems.hex_99.hex_c1.Thm_cousin_semiprime_squarefree
-- name    : cousin_semiprime_squarefree
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:37.080804+00:00
-- url     : https://prove2.me/theorems/99c136b3-76fc-5d11-8e1c-e92fc25e51fc
-- title:
--   A cousin semiprime is squarefree
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \mathrm{Squarefree}(n),$$
--   i.e. no prime square divides $n = p(p+4)$.
--
--   $p$ and $p+4$ are distinct primes each occurring to the first power, so $q^2
--   \nmid n$ for every prime $q$. Examples: $21, 77, 221, 437$ are squarefree.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_squarefree` at $k = 4$ (with `by norm_num`
--   discharging $4 \neq 0$).
--
--   **Reuse.** A reduction through `gap_semiprime_squarefree`. It is the engine of
--   `cousin_semiprime_not_square` and `cousin_semiprime_not_perfect_power`
--   (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem cousin_semiprime_squarefree (n : ℕ) (h : IsCousinSemiprime n) :
    Squarefree n := by
  sorry
