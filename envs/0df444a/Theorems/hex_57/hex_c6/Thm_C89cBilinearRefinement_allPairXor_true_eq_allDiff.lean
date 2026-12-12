-- Prove2me | Theorems.hex_57.hex_c6.Thm_C89cBilinearRefinement_allPairXor_true_eq_allDiff
-- name    : C89cBilinearRefinement.allPairXor_true_eq_allDiff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:21:43.923096+00:00
-- url     : https://prove2.me/theorems/57c6c664-4cb7-5399-abab-ea62ad3ebb91
-- title:
--   All Pair Xor true eq all Diff (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.allPairXor_true_eq_allDiff` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L116-L121

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.allPairXor_true_eq_allDiff :
    ∀ ps : List (Bool × Bool), allPairXor true ps = allDiff ps := by sorry
