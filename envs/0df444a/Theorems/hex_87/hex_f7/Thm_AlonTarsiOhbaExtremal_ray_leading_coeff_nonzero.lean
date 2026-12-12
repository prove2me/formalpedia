-- Prove2me | Theorems.hex_87.hex_f7.Thm_AlonTarsiOhbaExtremal_ray_leading_coeff_nonzero
-- name    : AlonTarsiOhbaExtremal.ray_leading_coeff_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:47:09.773307+00:00
-- url     : https://prove2.me/theorems/87f7e307-d873-5024-b5fc-52eef9c93f26
-- title:
--   Ray leading coeff nonzero (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.ray_leading_coeff_nonzero` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L494-L507

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.ray_leading_coeff_nonzero (a b : Int) (p : Nat) (hab : a < b) :
    altBinomSum p (2 * a - b) (2 * b - a) ≠ 0 := by sorry
