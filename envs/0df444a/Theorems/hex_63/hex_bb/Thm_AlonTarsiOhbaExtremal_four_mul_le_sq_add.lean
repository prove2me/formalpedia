-- Prove2me | Theorems.hex_63.hex_bb.Thm_AlonTarsiOhbaExtremal_four_mul_le_sq_add
-- name    : AlonTarsiOhbaExtremal.four_mul_le_sq_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:22.831536+00:00
-- url     : https://prove2.me/theorems/63bb995b-9ce4-558f-b8e5-f74c8a9f7bbe
-- title:
--   Four mul le sq add: Core AM-GM integer inequality: 4 * a * b <= (a + b)^2
-- statement:
--   Core AM-GM integer inequality: 4 * a * b <= (a + b)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.four_mul_le_sq_add` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L63-L106

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by sorry
