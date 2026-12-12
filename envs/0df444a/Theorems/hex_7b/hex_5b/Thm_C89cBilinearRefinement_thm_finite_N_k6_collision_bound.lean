-- Prove2me | Theorems.hex_7b.hex_5b.Thm_C89cBilinearRefinement_thm_finite_N_k6_collision_bound
-- name    : C89cBilinearRefinement.thm_finite_N_k6_collision_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:24:14.95453+00:00
-- url     : https://prove2.me/theorems/7b5b06c3-21dc-5757-ad01-19e73807db56
-- title:
--   Thm finite N k6 collision bound: Theorem 8 (Exact Finite-N K_6 Collision Upper Bound):
-- statement:
--   Theorem 8 (Exact Finite-N K_6 Collision Upper Bound):
--       For every N >= 6, the number of ordered 6-tuples in [N]^6 with at least one repeated vertex
--       is strictly bounded by 15 * N^5:
--         N^6 - N*(N-1)*(N-2)*(N-3)*(N-4)*(N-5) <= 15 * N^5.
--       (Used in the first-moment blow-up argument to prove liminf_{N->infty} min k_6 / C(N,6) <= t(K_6, W).)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_finite_N_k6_collision_bound` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L483-L497

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_finite_N_k6_collision_bound (N : Nat) (hN : N ≥ 6) :
    N ^ 6 ≤ N * (N - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5) + 15 * N ^ 5 := by sorry
