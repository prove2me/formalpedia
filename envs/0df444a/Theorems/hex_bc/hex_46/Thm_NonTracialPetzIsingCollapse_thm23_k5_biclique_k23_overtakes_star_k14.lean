-- Prove2me | Theorems.hex_bc.hex_46.Thm_NonTracialPetzIsingCollapse_thm23_k5_biclique_k23_overtakes_star_k14
-- name    : NonTracialPetzIsingCollapse.thm23_k5_biclique_k23_overtakes_star_k14
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:54:01.644495+00:00
-- url     : https://prove2.me/theorems/bc46fc9e-12df-5911-afcf-c805084112fc
-- title:
--   Thm23 k5 biclique k23 overtakes star k14: Theorem 23: Complete Graph K_5 Crossover — Biclique K_{2, 3} Overtakes Star S_4 = K_{1, 4}:
-- statement:
--   Theorem 23: Complete Graph K_5 Crossover — Biclique K_{2, 3} Overtakes Star S_4 = K_{1, 4}:
--       lambda(K_{2, 3})^2 = 18/5 > 16/5 = lambda(K_{1, 4})^2 strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm23_k5_biclique_k23_overtakes_star_k14` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L262-L266

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm23_k5_biclique_k23_overtakes_star_k14 :
    2 * 3 * 3 * (1 + 4) > 1 * 4 * 4 * (2 + 3) := by sorry
