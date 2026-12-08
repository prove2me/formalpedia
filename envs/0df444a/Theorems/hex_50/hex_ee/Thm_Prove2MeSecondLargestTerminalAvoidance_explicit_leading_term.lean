-- Prove2me | Theorems.hex_50.hex_ee.Thm_Prove2MeSecondLargestTerminalAvoidance_explicit_leading_term
-- name    : Prove2MeSecondLargestTerminalAvoidance.explicit_leading_term
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:17.025409+00:00
-- url     : https://prove2.me/theorems/50eeef17-04ca-5900-99b8-a06379fad439
-- title:
--   Exact leading term for the original length-five conjecture
-- statement:
--   The number of length-n permutations avoiding 12345, 12453, 13452 and 23451 is asymptotic to (27√3/(32π))·9ⁿ/n³. [Original source](https://arxiv.org/html/2103.06918v2#S6.SS3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-largest-terminal/FORMALIZATION.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.3, https://arxiv.org/html/2103.06918v2#S6.SS3

import Definitions.hex_37.hex_29.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 4 : ℝ) /
      scale (27*Real.sqrt 3/(32*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by sorry
