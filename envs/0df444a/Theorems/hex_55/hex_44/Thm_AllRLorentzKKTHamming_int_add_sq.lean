-- Prove2me | Theorems.hex_55.hex_44.Thm_AllRLorentzKKTHamming_int_add_sq
-- name    : AllRLorentzKKTHamming.int_add_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:37:11.23894+00:00
-- url     : https://prove2.me/theorems/55444123-68fa-5a69-b7bd-bde9df807b34
-- title:
--   Int add sq (ARR-2026-5EH1FZPQ0S89GTTT)
-- statement:
--   Formalized theorem `AllRLorentzKKTHamming.int_add_sq` from **All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, and Unweighted K4-Free Rigidity** (`ARR-2026-5EH1FZPQ0S89GTTT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L25-L27

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by sorry
