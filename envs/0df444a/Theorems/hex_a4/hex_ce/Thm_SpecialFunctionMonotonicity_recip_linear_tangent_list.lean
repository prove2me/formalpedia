-- Prove2me | Theorems.hex_a4.hex_ce.Thm_SpecialFunctionMonotonicity_recip_linear_tangent_list
-- name    : SpecialFunctionMonotonicity.recip_linear_tangent_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:48.903852+00:00
-- url     : https://prove2.me/theorems/a4ce101a-dae4-5201-a377-3d47b75c649f
-- title:
--   Recip linear tangent list (ARR-2026-0QZX22PPFQ9W4B2K)
-- statement:
--   Formalized theorem `SpecialFunctionMonotonicity.recip_linear_tangent_list` from **Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches, and O(x^-6) Digamma-Harmonic Bounds** (`ARR-2026-0QZX22PPFQ9W4B2K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L360-L372

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.recip_linear_tangent_list (D uBar : Int) (pts : List (Int × Int)) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) ^ 2 - (sumP pts * D * (D + uBar) + D * (sumP pts * uBar - sumPU pts)) * R.2) * V.2
      = V.1 * ((D + uBar) ^ 2 * R.2) := by sorry
