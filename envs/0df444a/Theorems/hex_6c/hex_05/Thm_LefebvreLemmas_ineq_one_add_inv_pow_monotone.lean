-- Prove2me | Theorems.hex_6c.hex_05.Thm_LefebvreLemmas_ineq_one_add_inv_pow_monotone
-- name    : LefebvreLemmas.ineq_one_add_inv_pow_monotone
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:05.272831+00:00
-- url     : https://prove2.me/theorems/6c051e9f-662f-58c5-95ab-d3ba17d350d6
-- title:
--   One add inv pow mono
-- statement:
--   For every integer $n \ge 1$,
--   $$\Big(1 + \frac{1}{n}\Big)^{n} \le \Big(1 + \frac{1}{n+1}\Big)^{n+1},$$
--   i.e. the sequence $(1+1/n)^n$ is nondecreasing.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Classical; folklore (monotonicity of (1+1/n)^n via Bernoulli inequality).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_one_add_inv_pow_monotone (n : ℕ) (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by sorry

end LefebvreLemmas
