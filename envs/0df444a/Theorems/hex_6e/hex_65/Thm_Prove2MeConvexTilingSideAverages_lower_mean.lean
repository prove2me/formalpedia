-- Prove2me | Theorems.hex_6e.hex_65.Thm_Prove2MeConvexTilingSideAverages_lower_mean
-- name    : Prove2MeConvexTilingSideAverages.lower_mean
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:47:54.44187+00:00
-- url     : https://prove2.me/theorems/6e65f680-d324-5cab-9c5d-c7f6c9124108
-- title:
--   Lower average at most six and infinitely many low-sided polygons
-- statement:
--   For every such tiling, arbitrarily large centered disks have average geometric side count at most 6+ε for each ε>0. Every tile has finitely many extreme vertices, and infinitely many tiles have at most six geometric sides. [Original source](https://arxiv.org/pdf/2406.10622v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/langi-wang-convex-tiling/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/langi-wang-convex-tiling/REVIEW.md)
-- source:
--   Lángi and Wang, The Honeycomb Conjecture in Normed Planes and an Alpha-Convex Variant of a Theorem of Dowker, journal Question 5.1, arXiv v4 Question 5.6, https://arxiv.org/pdf/2406.10622v4

import Definitions.hex_f7.hex_c9.Def_Prove2MeConvexTilingSideAverages

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

theorem Prove2MeConvexTilingSideAverages.lower_mean (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) :
    (∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ meanSides T R ≤ 6 + ε) ∧
    (∀ i, ((T.tiles i).extremePoints ℝ).Finite) ∧
    Set.Infinite {i : ℕ | sideCount (T.tiles i) ≤ 6} := by sorry
