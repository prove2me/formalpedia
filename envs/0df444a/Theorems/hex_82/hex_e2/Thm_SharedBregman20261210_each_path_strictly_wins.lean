-- Prove2me | Theorems.hex_82.hex_e2.Thm_SharedBregman20261210_each_path_strictly_wins
-- name    : SharedBregman20261210.each_path_strictly_wins
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:42:55.474683+00:00
-- url     : https://prove2.me/theorems/82e222c9-e89c-58ee-b7b6-ec1d6966c325
-- title:
--   Each interpolation path strictly wins on an open interval of two-scale loss weights
-- statement:
--   Fix two entropy loss scales $1/20$ and $999/1000$ and entropy penalty weight $1/2$. Independently optimize the shape in $[0,1]$ and the positive inverse stepsize on each of the arithmetic, power, geometric and harmonic paths. For each path there is a nonempty open interval of mixture weights on which its optimized curvature rate is strictly lower than the optimized rates on all three other paths. The comparison uses the same two loss scales and the same penalty for every interval.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 2, Across families. The four rational witnesses and strict gaps are recorded in SharedBregman20261210.four_path_certified_gaps.

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.each_path_strictly_wins (path : Path) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ w ∈ Set.Ioo l r, ∀ other : Path,
      other ≠ path →
        optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) path <
          optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) other := by sorry
