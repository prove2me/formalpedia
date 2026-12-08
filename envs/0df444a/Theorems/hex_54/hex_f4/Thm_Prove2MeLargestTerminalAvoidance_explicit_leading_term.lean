-- Prove2me | Theorems.hex_54.hex_f4.Thm_Prove2MeLargestTerminalAvoidance_explicit_leading_term
-- name    : Prove2MeLargestTerminalAvoidance.explicit_leading_term
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:05.409862+00:00
-- url     : https://prove2.me/theorems/54f431b0-958c-5414-9738-a9d748fa3cdf
-- title:
--   Exact leading term for the original length-five conjecture
-- statement:
--   The number of length-n permutations avoiding 12354, 12453, 13452 and 23451 is asymptotic to (625√3/(192π))·10ⁿ/n⁴. [Original source](https://arxiv.org/html/2103.06918v2#S6.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-asymptotic/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-asymptotic/AUDIT.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.4, https://arxiv.org/html/2103.06918v2#S6.SS4

import Definitions.hex_b2.hex_8a.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 5 : ℝ) /
      scale (625*Real.sqrt 3/(192*Real.pi)) 10 4 n) Filter.atTop (nhds 1) := by sorry
