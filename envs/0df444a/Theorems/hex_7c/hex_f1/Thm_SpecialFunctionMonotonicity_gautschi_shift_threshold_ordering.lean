-- Prove2me | Theorems.hex_7c.hex_f1.Thm_SpecialFunctionMonotonicity_gautschi_shift_threshold_ordering
-- name    : SpecialFunctionMonotonicity.gautschi_shift_threshold_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:31.448339+00:00
-- url     : https://prove2.me/theorems/7cf13f95-f7ed-5c4f-8015-d4b237161e6b
-- title:
--   Gautschi shift threshold ordering: Theorem 2.1(c): Exact cleared-integer certification of the Kershaw shift sandwich
-- statement:
--   Theorem 2.1(c): Exact cleared-integer certification of the Kershaw shift sandwich
--       s/2 < alpha_K(s) = sqrt(s + 1/4) - 1/2 < s < (s + 1)/2 for every s = p/d in (0, 1),
--       via (p + d)^2 < 4*p*d + d^2 < (2*p + d)^2, proving why Kershaw's tighter pointwise upper
--       shift alpha_K(s) strictly violates the alpha >= s complete-monotonicity threshold.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.gautschi_shift_threshold_ordering` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L148-L161

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.gautschi_shift_threshold_ordering (p d : Int) (hp : 0 < p) (hpd : p < d) :
    p < 2 * p ∧
    2 * p < d + p ∧
    (p + d) ^ 2 < 4 * p * d + d ^ 2 ∧
    4 * p * d + d ^ 2 < (2 * p + d) ^ 2 := by sorry
