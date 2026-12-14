-- Prove2me | Theorems.hex_6b.hex_bd.Thm_Kakeya_closedBall_subset_Icc
-- name    : Kakeya.closedBall_subset_Icc
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:37:57.194048+00:00
-- url     : https://prove2.me/theorems/6bbd1d59-22d7-5540-af21-4c6c2295850f
-- title:
--   closedBall subset Icc — closedBall subset Icc
-- statement:
--   Let $a,c$ be points of $\mathbb R^2$ and let $\rho,h$ be real, with $h>0$. If $|a_i-c_i|\le\rho$ coordinatewise, then every point at distance at most $h/4$ from $a$ lies in the closed aligned rectangle centered at $c$ with half-width $\rho+h$ in both coordinates.
--
--   **Formalization Note** This is the `Kakeya.closedBall_subset_Icc` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 695–708. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

lemma Kakeya.closedBall_subset_Icc {a c : Fin 2 → ℝ} {ρ h : ℝ} (hh : 0 < h)
    (ha : ∀ i, |a i - c i| ≤ ρ) (y : Fin 2 → ℝ) (hy : dist y a ≤ h / 4) :
    y ∈ Set.Icc (c - (ρ + h) • 1) (c + (ρ + h) • 1) := by sorry
