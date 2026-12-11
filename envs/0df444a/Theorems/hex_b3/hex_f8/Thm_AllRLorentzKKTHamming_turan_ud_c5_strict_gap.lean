-- Prove2me | Theorems.hex_b3.hex_f8.Thm_AllRLorentzKKTHamming_turan_ud_c5_strict_gap
-- name    : AllRLorentzKKTHamming.turan_ud_c5_strict_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:37:42.366128+00:00
-- url     : https://prove2.me/theorems/b3f8959d-54ec-5f65-a690-4783f2b8f8d1
-- title:
--   Turan ud c5 strict gap: C5^- strictly satisfies the signed/U(d) Liu-Tang-Zhang Turan bound:
-- statement:
--   C5^- strictly satisfies the signed/U(d) Liu-Tang-Zhang Turan bound:
--       s^+(-A(C5)) = 3 + sqrt(5) < 25/4 = ((1 - 1/2)*5)^2 <-> 4*sqrt(5) < 13 <-> 80 < 169.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.turan_ud_c5_strict_gap` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L52-L55

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.turan_ud_c5_strict_gap :
    (4 : Int) ^ 2 * 5 < 13 ^ 2 := by sorry
