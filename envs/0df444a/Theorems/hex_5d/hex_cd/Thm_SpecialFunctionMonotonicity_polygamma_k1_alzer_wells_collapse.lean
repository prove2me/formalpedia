-- Prove2me | Theorems.hex_5d.hex_cd.Thm_SpecialFunctionMonotonicity_polygamma_k1_alzer_wells_collapse
-- name    : SpecialFunctionMonotonicity.polygamma_k1_alzer_wells_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:58:18.281588+00:00
-- url     : https://prove2.me/theorems/5dcdfb40-92d2-5e4b-82ea-36b20c948963
-- title:
--   Polygamma k1 alzer wells collapse: Theorem 3.1(a2): Exact k = 1 Alzer-Wells collapse c_inf(m, 1) = m/(m+1) and
-- statement:
--   Theorem 3.1(a2): Exact k = 1 Alzer-Wells collapse c_inf(m, 1) = m/(m+1) and
--       c0(m, 1) = (m+1)/(m+2) in cleared factorial form for every m >= 1, with strict gap
--       1/((m+1)*(m+2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.polygamma_k1_alzer_wells_collapse` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L187-L199

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.polygamma_k1_alzer_wells_collapse (m : Nat) (hm : 1 ≤ m) :
    (fact m) ^ 2 * (m + 1) = m * (fact (m - 1) * fact (m + 1)) ∧
    (fact (m + 1)) ^ 2 * (m + 2) = (m + 1) * (fact m * fact (m + 2)) ∧
    m * (m + 2) + 1 = (m + 1) ^ 2 := by sorry
