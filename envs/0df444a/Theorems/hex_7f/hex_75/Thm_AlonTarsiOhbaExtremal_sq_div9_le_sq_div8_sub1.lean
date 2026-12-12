-- Prove2me | Theorems.hex_7f.hex_75.Thm_AlonTarsiOhbaExtremal_sq_div9_le_sq_div8_sub1
-- name    : AlonTarsiOhbaExtremal.sq_div9_le_sq_div8_sub1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:51.37186+00:00
-- url     : https://prove2.me/theorems/7f752025-7850-5026-b39c-a36ae1a98df8
-- title:
--   Sq div9 le sq div8 sub1: Helper: `S^2 / 9 <= S^2 / 8 - 1` for all `S >= 7`
-- statement:
--   Helper: `S^2 / 9 <= S^2 / 8 - 1` for all `S >= 7`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.sq_div9_le_sq_div8_sub1` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L745-L757

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.sq_div9_le_sq_div8_sub1 (S : Nat) (hS : 7 ≤ S) :
    (S * S) / 9 ≤ (S * S) / 8 - 1 := by sorry
