-- Prove2me | Theorems.hex_81.hex_3f.Thm_AllRLorentzKKTHamming_kt_join_c5_infinite_family_below_two_thirds
-- name    : AllRLorentzKKTHamming.kt_join_c5_infinite_family_below_two_thirds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:41:06.464379+00:00
-- url     : https://prove2.me/theorems/813fc7fc-78a6-5ee0-8cf4-a536064ed6a5
-- title:
--   Kt join c5 infinite family below two thirds: Infinite K4-free family K_t_bar join C5^- stays strictly below 2/3 for ALL t >= 1:
-- statement:
--   Infinite K4-free family K_t_bar join C5^- stays strictly below 2/3 for ALL t >= 1:
--       Proves 25*t^2 - 55*t + 120 > 0 for every integer t (discriminant -8975 < 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.kt_join_c5_infinite_family_below_two_thirds` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L425-L434

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.kt_join_c5_infinite_family_below_two_thirds (t : Int) :
    0 < 25 * t ^ 2 - 55 * t + 120 := by sorry
