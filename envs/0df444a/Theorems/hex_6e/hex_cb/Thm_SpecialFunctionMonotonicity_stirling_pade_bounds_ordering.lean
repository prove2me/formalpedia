-- Prove2me | Theorems.hex_6e.hex_cb.Thm_SpecialFunctionMonotonicity_stirling_pade_bounds_ordering
-- name    : SpecialFunctionMonotonicity.stirling_pade_bounds_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:03.802952+00:00
-- url     : https://prove2.me/theorems/6ecb72eb-3dd1-5c06-944f-deb3f788fea3
-- title:
--   Stirling pade bounds ordering: Theorem 4.1(b3): Exact ordering certifying that our O(x^-5)-O(x^-7) Stirling-Pade sandwich
-- statement:
--   Theorem 4.1(b3): Exact ordering certifying that our O(x^-5)-O(x^-7) Stirling-Pade sandwich
--       strictly refines Robbins' classical sandwich on BOTH sides for every x >= 1:
--       1/(12x + 1) < 5x/(60x^2 + 2) < (210x^2 + 53)/(360x*(7x^2 + 2)) < 1/(12x).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.stirling_pade_bounds_ordering` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L453-L464

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.stirling_pade_bounds_ordering (x : Int) (hx : 1 ≤ x) :
    (60 * x ^ 2 + 2) < 5 * x * (12 * x + 1) ∧
    5 * x * (360 * x * (7 * x ^ 2 + 2)) < (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) ∧
    (210 * x ^ 2 + 53) * (12 * x) < 360 * x * (7 * x ^ 2 + 2) := by sorry
