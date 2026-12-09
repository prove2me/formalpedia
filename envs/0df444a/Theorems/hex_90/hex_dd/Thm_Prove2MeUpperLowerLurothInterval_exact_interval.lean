-- Prove2me | Theorems.hex_90.hex_dd.Thm_Prove2MeUpperLowerLurothInterval_exact_interval
-- name    : Prove2MeUpperLowerLurothInterval.exact_interval
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:53:47.843763+00:00
-- url     : https://prove2.me/theorems/90ddf14b-8ba0-55c5-8d55-40a80c3689cc
-- title:
--   Exact upper/lower interval for every threshold
-- statement:
--   For every natural k≥2, the sum of the sets with all Lüroth digits at most k and at least k is exactly (a,1+a], where a=(k−1)/(k(k−1)−1). [Original source](https://arxiv.org/html/2506.12513v2#S2.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-upper-lower-luroth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-upper-lower-luroth/LEAN_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GravgaardLeeUpperLower.lean)
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.6, https://arxiv.org/html/2506.12513v2#S2.SS1

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval

open scoped BigOperators

theorem Prove2MeUpperLowerLurothInterval.exact_interval (k : ℕ) (hk : 2 ≤ k) :
    setSum (upperDigitSet k) (lowerDigitSet k) = Set.Ioc (diameter k) (1 + diameter k) := by sorry
