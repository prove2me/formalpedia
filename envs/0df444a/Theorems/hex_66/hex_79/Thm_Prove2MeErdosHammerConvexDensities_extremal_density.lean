-- Prove2me | Theorems.hex_66.hex_79.Thm_Prove2MeErdosHammerConvexDensities_extremal_density
-- name    : Prove2MeErdosHammerConvexDensities.extremal_density
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:11.48376+00:00
-- url     : https://prove2.me/theorems/66792f7c-e0ae-5e1c-b0bc-d6f4ffa8977e
-- title:
--   Minimum limiting density has decay exponent at least one half
-- statement:
--   For each k≥3, the minimum fraction of convex k-subsets among n planar points in general position converges as n tends to infinity. For every ε>0 and sufficiently large k the limiting density is at most 2^(-(1/2−ε)k²). [Original source](https://www.erdosproblems.com/838) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hammer-838/BINARY-LIMIT.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hammer-838/DENSITY.md)
-- source:
--   Erdős–Hammer problem and Goaoc et al., arXiv:1811.02236, Proposition 17, https://www.erdosproblems.com/838

import Definitions.hex_de.hex_25.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.extremal_density :
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by sorry
