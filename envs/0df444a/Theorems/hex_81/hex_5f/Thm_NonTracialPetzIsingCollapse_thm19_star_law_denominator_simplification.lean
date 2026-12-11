-- Prove2me | Theorems.hex_81.hex_5f.Thm_NonTracialPetzIsingCollapse_thm19_star_law_denominator_simplification
-- name    : NonTracialPetzIsingCollapse.thm19_star_law_denominator_simplification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:53:37.891616+00:00
-- url     : https://prove2.me/theorems/815f84ee-13ad-5566-b55f-9fca184b2a1b
-- title:
--   Thm19 star law denominator simplification: Theorem 19: Exact Star-Graph Denominator Factorization: (s + k/2)^2 - (k/2)^2 = s*(s + k)
-- statement:
--   Theorem 19: Exact Star-Graph Denominator Factorization: (s + k/2)^2 - (k/2)^2 = s*(s + k)
--       (cleared by 4: (2s + k)^2 - k^2 = 4*s*(s + k)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm19_star_law_denominator_simplification` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L233-L237

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm19_star_law_denominator_simplification (s k : Int) :
    (2 * s + k) * (2 * s + k) - k * k = 4 * s * (s + k) := by sorry
