-- Prove2me | Theorems.hex_9d.hex_96.Thm_Prove2MeSecondLargestTerminalAvoidance_all_pattern_lengths
-- name    : Prove2MeSecondLargestTerminalAvoidance.all_pattern_lengths
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:34.284304+00:00
-- url     : https://prove2.me/theorems/9d96d096-224c-53ef-b99d-fba93fe36388
-- title:
--   Second-largest-terminal asymptotic for all fixed lengths
-- statement:
--   For every d≥2, the A_{d+2,d+1} avoidance count is asymptotic to n times the count of avoiders of an increasing pattern of length d+1, divided by d(d−1). [Original source](https://arxiv.org/html/2103.06918v2#S6.SS3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/FORMALIZATION.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.3, https://arxiv.org/html/2103.06918v2#S6.SS3

import Definitions.hex_37.hex_29.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+1) : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)*((d : ℝ)-1))))
      Filter.atTop (nhds 1) := by sorry
