-- Prove2me | Theorems.hex_d1.hex_e8.Thm_ImmanantMatching_twoC1Cols_strict_two_cols
-- name    : ImmanantMatching.twoC1Cols_strict_two_cols
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:53:07.974289+00:00
-- url     : https://prove2.me/theorems/d1e8f02d-26fb-5d95-aa9e-229a51001c01
-- title:
--   Two C1 Cols strict two cols: Strictness of content extremality: whenever a partition has ≥ 2 nonempty columns
-- statement:
--   Strictness of content extremality: whenever a partition has ≥ 2 nonempty columns
--       (sumCols rest ≥ 1), 2 C_1(ν) > -|ν|(|ν| - 1) strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.twoC1Cols_strict_two_cols` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L333-L347

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.twoC1Cols_strict_two_cols (c : Nat) (rest : List Nat) (hS : sumCols rest ≥ 1) :
    twoC1Cols 0 (c :: rest) >
      -((sumCols (c :: rest) : Int) * ((sumCols (c :: rest) : Int) - 1)) := by sorry
