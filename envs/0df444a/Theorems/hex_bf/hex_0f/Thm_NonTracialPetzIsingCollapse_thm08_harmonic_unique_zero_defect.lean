-- Prove2me | Theorems.hex_bf.hex_0f.Thm_NonTracialPetzIsingCollapse_thm08_harmonic_unique_zero_defect
-- name    : NonTracialPetzIsingCollapse.thm08_harmonic_unique_zero_defect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:52:40.152428+00:00
-- url     : https://prove2.me/theorems/bf0f18a9-f06c-54c7-bd4f-2e48b593c1fe
-- title:
--   Thm08 harmonic unique zero defect: Theorem 8: Unique Harmonic Survival Criterion: for m >= 2*a*(d-a), the non-tracial defect
-- statement:
--   Theorem 8: Unique Harmonic Survival Criterion: for m >= 2*a*(d-a), the non-tracial defect
--       vanishes (m - 2*a*(d-a) = 0) if and only if m = 2*a*(d-a) (the Harmonic Petz mean).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm08_harmonic_unique_zero_defect` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L94-L101

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm08_harmonic_unique_zero_defect (a d m : Int) :
    (m - 2 * a * (d - a)) * (m - 2 * a * (d - a)) = 0 ↔ m = 2 * a * (d - a) := by sorry
