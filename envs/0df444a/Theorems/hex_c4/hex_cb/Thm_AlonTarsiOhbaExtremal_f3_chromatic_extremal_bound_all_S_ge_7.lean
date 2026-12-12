-- Prove2me | Theorems.hex_c4.hex_cb.Thm_AlonTarsiOhbaExtremal_f3_chromatic_extremal_bound_all_S_ge_7
-- name    : AlonTarsiOhbaExtremal.f3_chromatic_extremal_bound_all_S_ge_7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:57.420088+00:00
-- url     : https://prove2.me/theorems/c4cbbdfd-64d6-57f1-b564-d53fca5f7f71
-- title:
--   F3 chromatic extremal bound all S ge 7: **Unconditional All-`n >= 10` Exact 3-Chromatic Extremal Theorem (`F_3(n) = floor((n-3)^2/8) - 1`):**
-- statement:
--   **Unconditional All-`n >= 10` Exact 3-Chromatic Extremal Theorem (`F_3(n) = floor((n-3)^2/8) - 1`):**
--       For EVERY `1 <= a <= b <= c` with `S = a + b + c >= 7` (i.e. `n = S + 3 >= 10`),
--       at least one of our four self-contained Alon-Tarsi bounds (Source-Vertex, Half-Deg,
--       Single-Odd-Edge Torus, or Double-Odd-Edge Dixon) certifies `f(K_{a+1,b+1,c+1}) <= S^2/8 - 1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.f3_chromatic_extremal_bound_all_S_ge_7` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L779-L873

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.f3_chromatic_extremal_bound_all_S_ge_7 (a b c : Nat)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hS : 7 ≤ a + b + c) :
    let S := a + b + c
    let T := (S * S) / 8 - 1
    let d1 := (a * b) / 2 + (a * c) / 2
    let d2 := (a * b) / 2 + (b * c) / 2
    let d3 := (a * c) / 2 + (b * c) / 2
    (a * (b + c) ≤ T ∧ (b * c) / 2 - 1 ≤ T) ∨
    (d1 ≤ T ∧ d2 ≤ T ∧ d3 ≤ T) ∨
    (((a * c) % 2 = 0 ∨ (b * c) % 2 = 0) ∧ d1 ≤ T ∧ d2 ≤ T ∧ d3 - 1 ≤ T) ∨
    ((a * b) % 2 = 0 ∧ (a * c) % 2 = 0 ∧ d1 ≤ T ∧ d2 - 1 ≤ T ∧ d3 - 1 ≤ T) := by sorry
