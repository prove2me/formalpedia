-- Prove2me | Theorems.hex_84.hex_3c.Thm_Prove2MeErdosHammerConvexDensities_binary_probability
-- name    : Prove2MeErdosHammerConvexDensities.binary_probability
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:21.239767+00:00
-- url     : https://prove2.me/theorems/843ce9e8-73a5-5d1b-bba7-78b4aea47c3e
-- title:
--   The actual binary order-type limit has the exact recurrence and exponent
-- statement:
--   For every k≥2 the fraction of convex ordered k-samples from finite binary words converges to the stated two-chain recurrence. As k grows, its base-two logarithm differs from −k²/4 by at most C k log₂(k+1) for an absolute C. [Original source](https://www.erdosproblems.com/838) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hammer-838/BINARY-LIMIT.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hammer-838/DENSITY.md)
-- source:
--   Erdős–Hammer problem and Goaoc et al., arXiv:1811.02236, Proposition 17, https://www.erdosproblems.com/838

import Definitions.hex_de.hex_25.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.binary_probability :
    (∀ k : ℕ, 2 ≤ k → Filter.Tendsto (binaryFraction k) Filter.atTop (nhds (convexProb k))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      |log2 (convexProb k)+(k : ℝ)^2/4| ≤ C*k*log2 ((k : ℝ)+1) := by sorry
