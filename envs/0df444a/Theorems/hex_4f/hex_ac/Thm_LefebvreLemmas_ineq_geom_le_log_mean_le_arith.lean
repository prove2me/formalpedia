-- Prove2me | Theorems.hex_4f.hex_ac.Thm_LefebvreLemmas_ineq_geom_le_log_mean_le_arith
-- name    : LefebvreLemmas.ineq_geom_le_log_mean_le_arith
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.977001+00:00
-- url     : https://prove2.me/theorems/4fac3ce9-b091-5e82-8147-0b78ec22867d
-- title:
--   Log mean
-- statement:
--   For reals $0 < a < b$, the logarithmic mean $L(a,b) = \frac{b-a}{\log b - \log a}$ satisfies
--   $$\sqrt{ab} \;\le\; L(a,b) \;\le\; \frac{a+b}{2}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   B. C. Carlson, The logarithmic mean, Amer. Math. Monthly 79 (1972), 615-618.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_geom_le_log_mean_le_arith (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Real.sqrt (a * b) ≤ (b - a) / (Real.log b - Real.log a) ∧
      (b - a) / (Real.log b - Real.log a) ≤ (a + b) / 2 := by sorry

end LefebvreLemmas
