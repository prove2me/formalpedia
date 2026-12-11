-- Prove2me | Theorems.hex_56.hex_3a.Thm_NonTracialPetzIsingCollapse_thm01_sld_minus_harmonic_exact_square
-- name    : NonTracialPetzIsingCollapse.thm01_sld_minus_harmonic_exact_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:51:46.441033+00:00
-- url     : https://prove2.me/theorems/563a62b1-30ec-5bdf-9472-22fa4e2728c5
-- title:
--   Thm01 sld minus harmonic exact square: Theorem 1: For q = a/d (0 < a < d), the Harmonic mean 2*q*(1-q) equals 2*a*(d-a)/d^2,
-- statement:
--   Theorem 1: For q = a/d (0 < a < d), the Harmonic mean 2*q*(1-q) equals 2*a*(d-a)/d^2,
--       and the SLD-minus-Harmonic excess equals (2*a - d)^2 / (2*d^2) > 0 whenever 2*a != d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm01_sld_minus_harmonic_exact_square` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L19-L23

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm01_sld_minus_harmonic_exact_square (a d : Int) :
    d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := by sorry
