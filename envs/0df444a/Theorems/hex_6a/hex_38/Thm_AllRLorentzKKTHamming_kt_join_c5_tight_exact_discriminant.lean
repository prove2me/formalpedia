-- Prove2me | Theorems.hex_6a.hex_38.Thm_AllRLorentzKKTHamming_kt_join_c5_tight_exact_discriminant
-- name    : AllRLorentzKKTHamming.kt_join_c5_tight_exact_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:41:12.531901+00:00
-- url     : https://prove2.me/theorems/6a385020-839b-51f7-8b11-430e0cb5834d
-- title:
--   Kt join c5 tight exact discriminant: Tight exact analytic discriminant for the anti-signed infinite family -(K_t_bar join C5^-):
-- statement:
--   Tight exact analytic discriminant for the anti-signed infinite family -(K_t_bar join C5^-):
--       Using 3*sqrt(5) > 6 (45 > 36), s^+(-A_t) < 2/3*(10+10t) follows from
--       25*t^2 - 70*t + 85 = (5*t - 7)^2 + 36 > 0 for every integer t!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.kt_join_c5_tight_exact_discriminant` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L436-L446

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.kt_join_c5_tight_exact_discriminant (t : Int) :
    0 < 25 * t ^ 2 - 70 * t + 85 := by sorry
