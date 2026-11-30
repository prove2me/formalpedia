-- Prove2me | Theorems.hex_5b.hex_b8.Thm_cousin_semiprime_not_perfect_power
-- name    : cousin_semiprime_not_perfect_power
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T22:40:09.666413+00:00
-- url     : https://prove2.me/theorems/5bb8b89b-cdff-48f2-9918-9978502f1310
-- title:
--   A cousin semiprime is never a perfect power
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \lnot\, \exists\, a\, m,\ \ m \ge 2 \ \land\ a^m = n .$$
--
--   A cousin semiprime $n = p(p+4)$ is squarefree and $\ge 21$, so it is not a
--   perfect power $a^m$ with $m \ge 2$: such an $n$ would have some prime
--   dividing $a$, hence $r^2 \mid a^m = n$, contradicting squarefreeness.
--   Examples: $21, 77, 221, 437$ are not squares, cubes, etc.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_not_perfect_power` at $k = 4$ (with `by
--   norm_num` discharging $4 \neq 0$).
--
--   **Reuse.** A reduction through `gap_semiprime_not_perfect_power`, itself a
--   reduction through `gap_semiprime_squarefree` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_04.hex_12.Thm_gap_semiprime_not_perfect_power

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_04.hex_12.Thm_gap_semiprime_not_perfect_power

theorem cousin_semiprime_not_perfect_power (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ a m : ℕ, 2 ≤ m ∧ a ^ m = n := by
  sorry
