-- Prove2me | Theorems.hex_8d.hex_42.Thm_SpecialFunctionMonotonicity_polygamma_k2_collapse_identity
-- name    : SpecialFunctionMonotonicity.polygamma_k2_collapse_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:24.419396+00:00
-- url     : https://prove2.me/theorems/8d4282e9-9a2f-513a-82bb-30c62668d812
-- title:
--   Polygamma k2 collapse identity: Theorem 3.1(a3): Exact k = 2 step-2 polygamma threshold collapse
-- statement:
--   Theorem 3.1(a3): Exact k = 2 step-2 polygamma threshold collapse
--       c_inf(m, 2) = m*(m+1)/((m+2)*(m+3)) and c0(m, 2) = (m+1)*(m+2)/((m+3)*(m+4))
--       in cleared factorial form for every m >= 1, with strict separation c_inf(m, 2) < c0(m, 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.polygamma_k2_collapse_identity` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L201-L224

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.polygamma_k2_collapse_identity (m : Nat) (hm : 1 ≤ m) :
    (fact (m + 1)) ^ 2 * ((m + 2) * (m + 3))
      = (m * (m + 1)) * (fact (m - 1) * fact (m + 3)) ∧
    (fact (m + 2)) ^ 2 * ((m + 3) * (m + 4))
      = ((m + 1) * (m + 2)) * (fact m * fact (m + 4)) ∧
    m * (m + 1) * (m + 4) < (m + 1) * (m + 2) * (m + 2) := by sorry
