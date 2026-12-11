-- Prove2me | Theorems.hex_d8.hex_d5.Thm_AllRLorentzKKTHamming_unweighted_k4_free_ordering
-- name    : AllRLorentzKKTHamming.unweighted_k4_free_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:40:17.23684+00:00
-- url     : https://prove2.me/theorems/d8d593fe-1e12-5be9-8cc6-d44a5347981a
-- title:
--   Unweighted k4 free ordering: Strict ordering between extremal unweighted C7_bar and M8_bar below 2/3:
-- statement:
--   Strict ordering between extremal unweighted C7_bar and M8_bar below 2/3:
--       663993 < 665029 < 666666 < 2/3 * 10^6.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.unweighted_k4_free_ordering` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L448-L451

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.unweighted_k4_free_ordering :
    (663993 : Int) < 665029 ∧ 3 * (665029 : Int) < 2 * 1000000 := by sorry
