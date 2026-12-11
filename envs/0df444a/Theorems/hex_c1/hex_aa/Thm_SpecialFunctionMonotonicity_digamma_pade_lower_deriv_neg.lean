-- Prove2me | Theorems.hex_c1.hex_aa.Thm_SpecialFunctionMonotonicity_digamma_pade_lower_deriv_neg
-- name    : SpecialFunctionMonotonicity.digamma_pade_lower_deriv_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:59:00.636796+00:00
-- url     : https://prove2.me/theorems/c1aa13c2-b36f-5c16-992d-e1a671dc3356
-- title:
--   Digamma pade lower deriv neg: Theorem 6.1(b1): Exact shifted-polynomial positivity certifying d/dy step_dig_lo(y) < 0
-- statement:
--   Theorem 6.1(b1): Exact shifted-polynomial positivity certifying d/dy step_dig_lo(y) < 0
--       for every y >= 1 (y = m + 1, m >= 0), proving the all-x >= 0 O(x^-6) digamma-harmonic
--       Pade lower bound 1/(24*(x+1/2)^2 + 21/5) < psi(x+1) - ln(x+1/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.digamma_pade_lower_deriv_neg` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L597-L614

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.digamma_pade_lower_deriv_neg (m : Int) (hm : 0 ≤ m) :
    let y := m + 1
    3313600 * y ^ 4 - 531760 * y ^ 2 + 250563
      = 3313600 * m ^ 4 + 13254400 * m ^ 3 + 19349840 * m ^ 2 + 12190880 * m + 3032403 ∧
    0 < 3313600 * y ^ 4 - 531760 * y ^ 2 + 250563 := by sorry
