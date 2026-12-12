-- Prove2me | Theorems.hex_84.hex_ef.Thm_AlonTarsiOhbaExtremal_nine_mul_a_le_two_sq
-- name    : AlonTarsiOhbaExtremal.nine_mul_a_le_two_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:45.001521+00:00
-- url     : https://prove2.me/theorems/84ef6cb6-4199-5acf-9586-4f850f15a356
-- title:
--   Nine mul a le two sq: Helper: `9 * a * (b + c) <= 2 * (a + b + c)^2` whenever `a <= b <= c`
-- statement:
--   Helper: `9 * a * (b + c) <= 2 * (a + b + c)^2` whenever `a <= b <= c`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.nine_mul_a_le_two_sq` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L707-L743

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.nine_mul_a_le_two_sq (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    9 * (a * (b + c)) ≤ 2 * ((a + b + c) * (a + b + c)) := by sorry
