-- Prove2me | Theorems.hex_d1.hex_a8.Thm_HKOT23_FiniteSampler_independent_walk_moment
-- name    : HKOT23.FiniteSampler.independent_walk_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:27:56.765145+00:00
-- url     : https://prove2.me/theorems/d1a8ed93-4fdf-5083-9ca0-11dc3fa17028
-- title:
--   Moment of an independent finite gate walk
-- statement:
--   The uniform average of the chronological product for independent gate choices is the corresponding power of the single-step average.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open scoped BigOperators

theorem HKOT23.FiniteSampler.independent_walk_moment {S R : Type*} [Fintype S] [Nonempty S] [Semiring R] [Module ℚ≥0 R]
    [IsScalarTower ℚ≥0 R R] [SMulCommClass ℚ≥0 R R]
    (G : S → R) (L : ℕ) :
    (𝔼 r : Fin L → S, (List.ofFn (fun j => G (r j))).reverse.prod) =
      (𝔼 s, G s)^L := by sorry
