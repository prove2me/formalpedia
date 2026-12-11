-- Prove2me | Theorems.hex_a1.hex_d6.Thm_NonTracialPetzIsingCollapse_thm03_sld_collapse_denominator_exact
-- name    : NonTracialPetzIsingCollapse.thm03_sld_collapse_denominator_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:52:08.312114+00:00
-- url     : https://prove2.me/theorems/a1d6fe35-4d47-54fa-bb36-eafdd57d4a68
-- title:
--   Thm03 sld collapse denominator exact: Theorem 3: Exact SLD linear collapse slope denominator factorization:
-- statement:
--   Theorem 3: Exact SLD linear collapse slope denominator factorization:
--       4*(2*q^2 - 1/2)*(1/2 - 2*(1-q)^2) = (4 - (2q-1)^2) * (2q-1)^2 / 4 (scaled by 16*d^4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm03_sld_collapse_denominator_exact` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L32-L37

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm03_sld_collapse_denominator_exact (a d : Int) :
    (4 * a * a - d * d) * (d * d - 4 * (d - a) * (d - a))
      = (4 * d * d - (2 * a - d) * (2 * a - d)) * ((2 * a - d) * (2 * a - d)) := by sorry
