-- Prove2me | Theorems.hex_55.hex_87.Thm_QuantumMarginalMonogamy_shadow_dual_n4_all_d
-- name    : QuantumMarginalMonogamy.shadow_dual_n4_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:02:04.377927+00:00
-- url     : https://prove2.me/theorems/55878583-cc77-584b-9425-7d3c3c28321b
-- title:
--   Shadow dual n4 all d: Theorem 4.1(a): Universal n = 4 shadow-dual purity floor for all local dimensions d >= 2,
-- statement:
--   Theorem 4.1(a): Universal n = 4 shadow-dual purity floor for all local dimensions d >= 2,
--       disproving AME(4,2) with tight bound P_2 >= 1/3 (E_2 <= 8/9).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.shadow_dual_n4_all_d` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L345-L356

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.shadow_dual_n4_all_d
    (d A1 A2 : Int) (hd : 2 ≤ d)
    (hS4 : 0 ≤ 2 - 2 * A1 + A2)
    (hW1 : 0 ≤ d * A1 - 4) :
    2 * (A1 - 1) ≤ A2 ∧
    2 * (4 - d) ≤ d * A2 := by sorry
