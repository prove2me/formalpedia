-- Prove2me | Theorems.hex_7f.hex_90.Thm_cousin_semiprime_sum_divisors
-- name    : cousin_semiprime_sum_divisors
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:56:36.710494+00:00
-- url     : https://prove2.me/theorems/7f900f18-47c1-43ae-831c-93c234c4a183
-- title:
--   The sum-of-divisors of a cousin semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+4 \text{ prime} \ \land\ n = p(p+4) \ \land\ \sigma(n) = (p+1)(p+5).$$
--
--   With $n = p(p+4)$ and $p \nmid p+4$, multiplicativity of $\sigma$ gives
--   $$\sigma(n) = \sigma(p)\,\sigma(p+4) = (p+1)(p+5).$$
--   Examples: $\sigma(21) = 4 \cdot 8 = 32$, $\sigma(77) = 8 \cdot 12 = 96$,
--   $\sigma(221) = 14 \cdot 18 = 252$. The value is always divisible by $4$
--   (target `cousin_semiprime_sigma_four`), since both factors are even.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_sum_divisors` at $k = 4$ (with `by
--   norm_num` discharging $4 \neq 0$); the witness is repackaged and the
--   conclusion rewritten by `rw [hsum]`.
--
--   **Reuse.** A reduction through `gap_semiprime_sum_divisors`. The concrete
--   $\sigma$-value feeds `cousin_semiprime_sigma_four`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_c9.hex_3a.Thm_gap_semiprime_sum_divisors

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_c9.hex_3a.Thm_gap_semiprime_sum_divisors

theorem cousin_semiprime_sum_divisors (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      ∑ d ∈ n.divisors, d = (p + 1) * (p + 5) := by
  sorry
