-- Prove2me | Theorems.hex_b9.hex_6d.Thm_AlonTarsiOhbaExtremal_sum_ceil_half_eq
-- name    : AlonTarsiOhbaExtremal.sum_ceil_half_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:03.815393+00:00
-- url     : https://prove2.me/theorems/b96d8645-4142-566f-a747-e539f8cc6dd8
-- title:
--   Sum ceil half eq: Exact identity relating list-sum of (x + 2) / 2 to list-sum of (x / 2) + length
-- statement:
--   Exact identity relating list-sum of (x + 2) / 2 to list-sum of (x / 2) + length.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.sum_ceil_half_eq` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L32-L39

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.sum_ceil_half_eq (xs : List Nat) :
    (xs.map (fun x => (x + 2) / 2)).sum = (xs.map (· / 2)).sum + xs.length := by sorry
