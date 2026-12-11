-- Prove2me | Theorems.hex_7a.hex_12.Thm_SpecialFunctionMonotonicity_digamma_upper_kernel_series_coeff_pos
-- name    : SpecialFunctionMonotonicity.digamma_upper_kernel_series_coeff_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:41.912994+00:00
-- url     : https://prove2.me/theorems/7a12cd96-823a-542b-9ec2-7420c4146c35
-- title:
--   Digamma upper kernel series coeff pos: Theorem 6.1(a): Exact Taylor coefficient factorization 4*(2m)*(2m+1) - 24 = 8*(m-1)*(2m+3)
-- statement:
--   Theorem 6.1(a): Exact Taylor coefficient factorization 4*(2m)*(2m+1) - 24 = 8*(m-1)*(2m+3)
--       for the upper digamma Laplace kernel (t^2 - 24)*sinh(t/2) + 12*t: vanishes at m = 1
--       and is strictly positive for all m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.digamma_upper_kernel_series_coeff_pos` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L582-L595

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.digamma_upper_kernel_series_coeff_pos (m : Nat) (hm : 1 ≤ m) :
    4 * (2 * m) * (2 * m + 1) = 24 + 8 * (m - 1) * (2 * m + 3) ∧
    (2 ≤ m → 0 < 8 * (m - 1) * (2 * m + 3)) := by sorry
