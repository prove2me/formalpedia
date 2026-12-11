-- Prove2me | Theorems.hex_61.hex_06.Thm_SpecialFunctionMonotonicity_digamma_pade_sandwich_width_pos
-- name    : SpecialFunctionMonotonicity.digamma_pade_sandwich_width_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:00.250423+00:00
-- url     : https://prove2.me/theorems/6106fb6c-fac5-5bd4-9f59-11b56fd5e4ac
-- title:
--   Digamma pade sandwich width pos: Theorem 6.1(c): Exact cleared-denominator sandwich width and x = 0 (u = 1/2) enclosure:
-- statement:
--   Theorem 6.1(c): Exact cleared-denominator sandwich width and x = 0 (u = 1/2) enclosure:
--       for u = uNum/uDen > 0, 1/(24*u^2) - 1/(24*u^2 + 21/5) = 21*uDen^4 / (A*(5*A + 21*uDen^2)) > 0
--       with A = 24*uNum^2, and at x = 0 (u = 1/2): 5/51 < 1/6 with exact gap 7/102 (21/306).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.digamma_pade_sandwich_width_pos` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L649-L669

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.digamma_pade_sandwich_width_pos (uNum uDen : Int) (hu : 0 < uNum) (hd : 0 < uDen) :
    let A := 24 * uNum ^ 2
    uDen ^ 2 * (5 * A + 21 * uDen ^ 2) - 5 * uDen ^ 2 * A = 21 * uDen ^ 4 ∧
    0 < A * (5 * A + 21 * uDen ^ 2) ∧
    0 < 21 * uDen ^ 4 ∧
    (5 * 6 < 1 * 51 ∧ 51 - 30 = 21) := by sorry
