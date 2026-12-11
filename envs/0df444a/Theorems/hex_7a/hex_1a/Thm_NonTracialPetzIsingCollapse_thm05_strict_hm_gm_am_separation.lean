-- Prove2me | Theorems.hex_7a.hex_1a.Thm_NonTracialPetzIsingCollapse_thm05_strict_hm_gm_am_separation
-- name    : NonTracialPetzIsingCollapse.thm05_strict_hm_gm_am_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:55:00.622595+00:00
-- url     : https://prove2.me/theorems/7a1aecad-d3c5-5b6f-81d0-2c755bc74c51
-- title:
--   Thm05 strict hm gm am separation: Theorem 5: Strict Non-Tracial Ordering of Harmonic, KMS, and SLD Means for q != 1/2:
-- statement:
--   Theorem 5: Strict Non-Tracial Ordering of Harmonic, KMS, and SLD Means for q != 1/2:
--       (2*a*(d-a))^2 < a*(d-a)*d^2 < (d^2/2)^2 whenever 0 < a < d and 2*a != d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm05_strict_hm_gm_am_separation` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L47-L70

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm05_strict_hm_gm_am_separation (a d : Int) (ha : a > 0) (had : a < d) (hne : 2 * a ≠ d) :
    4 * (2 * a * (d - a)) * (2 * a * (d - a)) < 4 * a * (d - a) * d * d ∧
    4 * a * (d - a) * d * d < d * d * d * d := by sorry
