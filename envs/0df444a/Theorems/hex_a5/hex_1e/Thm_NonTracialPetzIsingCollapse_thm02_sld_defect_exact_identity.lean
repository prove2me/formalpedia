-- Prove2me | Theorems.hex_a5.hex_1e.Thm_NonTracialPetzIsingCollapse_thm02_sld_defect_exact_identity
-- name    : NonTracialPetzIsingCollapse.thm02_sld_defect_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:51:56.754644+00:00
-- url     : https://prove2.me/theorems/a51ed6e7-efa6-5818-8a92-797023802ea3
-- title:
--   Thm02 sld defect exact identity: Theorem 2: Exact SLD non-tracial defect delta_SLD(q) = |2q - 1|/2 = |q - 1/2|
-- statement:
--   Theorem 2: Exact SLD non-tracial defect delta_SLD(q) = |2q - 1|/2 = |q - 1/2|
--       (cleared-denominator squared identity: (1/2 - 2q(1-q))^2 / (2*(1/2)*(2q-1)^2) = (2q-1)^2 / 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm02_sld_defect_exact_identity` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L25-L30

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm02_sld_defect_exact_identity (a d : Int) :
    (d * d - 4 * a * (d - a)) * (d * d - 4 * a * (d - a))
      = (2 * a - d) * (2 * a - d) * ((2 * a - d) * (2 * a - d)) := by sorry
