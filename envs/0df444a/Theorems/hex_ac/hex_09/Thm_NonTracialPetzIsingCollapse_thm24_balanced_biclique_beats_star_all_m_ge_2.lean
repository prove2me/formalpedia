-- Prove2me | Theorems.hex_ac.hex_09.Thm_NonTracialPetzIsingCollapse_thm24_balanced_biclique_beats_star_all_m_ge_2
-- name    : NonTracialPetzIsingCollapse.thm24_balanced_biclique_beats_star_all_m_ge_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:54:07.254843+00:00
-- url     : https://prove2.me/theorems/ac090233-cb77-5b0e-86bc-0c2cc0ff4c0e
-- title:
--   Thm24 balanced biclique beats star all m ge 2: Theorem 24: Balanced Biclique K_{m, m} Linear Scaling Strictly Beats Star S_m for All m >= 2:
-- statement:
--   Theorem 24: Balanced Biclique K_{m, m} Linear Scaling Strictly Beats Star S_m for All m >= 2:
--       m^2/2 > m^2/(m + 1) iff m + 1 > 2 (i.e. m >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm24_balanced_biclique_beats_star_all_m_ge_2` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L268-L275

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm24_balanced_biclique_beats_star_all_m_ge_2 (m : Int) (hm : m ≥ 2) :
    m * m * (m + 1) > 2 * m * m := by sorry
