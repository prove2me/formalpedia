-- Prove2me | Theorems.hex_a3.hex_cd.Thm_AlonTarsiOhbaExtremal_extremal_formula_eq_bipartite
-- name    : AlonTarsiOhbaExtremal.extremal_formula_eq_bipartite
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:31.071818+00:00
-- url     : https://prove2.me/theorems/a3cd955f-bcdf-5b69-b02e-ff390f2df507
-- title:
--   Extremal formula eq bipartite: Exact identity: ((n - 2)^2) / 8 = ((ceil(n/2) - 1) * (floor(n/2) - 1)) / 2 for all n >= 2
-- statement:
--   Exact identity: ((n - 2)^2) / 8 = ((ceil(n/2) - 1) * (floor(n/2) - 1)) / 2 for all n >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.extremal_formula_eq_bipartite` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L108-L145

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.extremal_formula_eq_bipartite (n : Nat) (hn : 2 ≤ n) :
    ((n - 2) * (n - 2)) / 8 = (((n + 1) / 2 - 1) * (n / 2 - 1)) / 2 := by sorry
