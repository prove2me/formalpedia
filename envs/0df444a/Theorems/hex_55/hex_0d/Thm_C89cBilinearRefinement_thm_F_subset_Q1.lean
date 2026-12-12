-- Prove2me | Theorems.hex_55.hex_0d.Thm_C89cBilinearRefinement_thm_F_subset_Q1
-- name    : C89cBilinearRefinement.thm_F_subset_Q1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:03.856131+00:00
-- url     : https://prove2.me/theorems/550da1bb-86aa-5515-8353-dc0d37427902
-- title:
--   Thm F subset Q1: Theorem 1 (Universal Cut Membership in Q = 1): Every z in F_m satisfies Q_m(z) = true
-- statement:
--   Theorem 1 (Universal Cut Membership in Q = 1): Every z in F_m satisfies Q_m(z) = true.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_F_subset_Q1` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L123-L130

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_F_subset_Q1 (ps : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hF : inF ps zm2 zm1 = true) : Q_ell ps zm2 zm1 = true := by sorry
