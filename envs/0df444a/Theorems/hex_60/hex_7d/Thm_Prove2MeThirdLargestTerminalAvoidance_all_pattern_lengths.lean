-- Prove2me | Theorems.hex_60.hex_7d.Thm_Prove2MeThirdLargestTerminalAvoidance_all_pattern_lengths
-- name    : Prove2MeThirdLargestTerminalAvoidance.all_pattern_lengths
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:49.233144+00:00
-- url     : https://prove2.me/theorems/607d869f-a4dd-5142-9732-f375fbe8419a
-- title:
--   Third-largest-terminal asymptotic for all fixed lengths
-- statement:
--   For every d≥3, the A_{d+2,d} avoidance count is asymptotic to n times the count of avoiders of an increasing pattern of length d+1, divided by d². [Original source](https://arxiv.org/html/2103.06918v2#S6.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-third-largest-terminal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-third-largest-terminal/AUDIT.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.2, https://arxiv.org/html/2103.06918v2#S6.SS2

import Definitions.hex_8f.hex_e8.Def_Prove2MeThirdLargestTerminalAvoidance

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeThirdLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 3 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) d : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)^2)))
      Filter.atTop (nhds 1) := by sorry
