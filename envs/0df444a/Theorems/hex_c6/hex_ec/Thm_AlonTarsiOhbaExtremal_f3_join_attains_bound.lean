-- Prove2me | Theorems.hex_c6.hex_ec.Thm_AlonTarsiOhbaExtremal_f3_join_attains_bound
-- name    : AlonTarsiOhbaExtremal.f3_join_attains_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:51.710621+00:00
-- url     : https://prove2.me/theorems/c6ec20ff-d90e-58a7-822e-0f60bb3658bf
-- title:
--   F3 join attains bound: Exact lower bound attainment by `K_1 vee K_{ceil((n-1)/2), floor((n-1)/2)}` for `n >= 6`
-- statement:
--   Exact lower bound attainment by `K_1 vee K_{ceil((n-1)/2), floor((n-1)/2)}` for `n >= 6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.f3_join_attains_bound` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L699-L705

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.f3_join_attains_bound (n : Nat) (hn : 6 ≤ n) :
    (((n - 1 + 1) / 2 - 1) * ((n - 1) / 2 - 1)) / 2 - 1 = ((n - 3) * (n - 3)) / 8 - 1 := by sorry
