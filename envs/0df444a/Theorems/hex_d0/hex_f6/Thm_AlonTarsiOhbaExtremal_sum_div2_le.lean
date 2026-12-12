-- Prove2me | Theorems.hex_d0.hex_f6.Thm_AlonTarsiOhbaExtremal_sum_div2_le
-- name    : AlonTarsiOhbaExtremal.sum_div2_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:43:52.025293+00:00
-- url     : https://prove2.me/theorems/d0f6aa98-266f-5485-a45e-f4e517c8ea58
-- title:
--   Sum div2 le: Superadditivity of floor-division by 2 over lists
-- statement:
--   Superadditivity of floor-division by 2 over lists.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.sum_div2_le` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L24-L30

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.sum_div2_le (xs : List Nat) : (xs.map (· / 2)).sum ≤ xs.sum / 2 := by sorry
