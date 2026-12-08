-- Prove2me | Theorems.hex_7b.hex_11.Thm_Prove2MeLargestTerminalAvoidance_all_pattern_lengths
-- name    : Prove2MeLargestTerminalAvoidance.all_pattern_lengths
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:43.413677+00:00
-- url     : https://prove2.me/theorems/7b11a9cf-e67d-567e-b628-9a308babd856
-- title:
--   Largest-terminal asymptotic for every fixed length
-- statement:
--   For every d≥1, the count for A_{d+2,d+2} is asymptotic to the number of avoiders of an increasing pattern of length d+1, times ((d²+1)/d²)ⁿ, times (d²/(d²+1))^((1−d²)/2), times (d/(d+1))^d. [Original source](https://arxiv.org/html/2103.06918v2#S6.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-asymptotic/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-asymptotic/AUDIT.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.4, https://arxiv.org/html/2103.06918v2#S6.SS4

import Definitions.hex_b2.hex_8a.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+2) : ℝ) / extendedScale d n)
      Filter.atTop (nhds 1) := by sorry
