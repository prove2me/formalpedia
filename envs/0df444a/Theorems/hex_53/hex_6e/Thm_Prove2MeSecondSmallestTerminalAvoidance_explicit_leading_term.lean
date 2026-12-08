-- Prove2me | Theorems.hex_53.hex_6e.Thm_Prove2MeSecondSmallestTerminalAvoidance_explicit_leading_term
-- name    : Prove2MeSecondSmallestTerminalAvoidance.explicit_leading_term
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:15.246624+00:00
-- url     : https://prove2.me/theorems/536e6efb-1d6a-5cea-9f6d-d1130907120f
-- title:
--   Exact leading term for the original length-five conjecture
-- statement:
--   The number of length-n permutations avoiding 12345, 12354, 12453 and 23451 is asymptotic to (9√3/(16π))·9ⁿ/n³. [Original source](https://arxiv.org/html/2103.06918v2#S6.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-smallest-terminal/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/pantone-bona-second-smallest-terminal/AUDIT.md)
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.1, https://arxiv.org/html/2103.06918v2#S6.SS1

import Definitions.hex_58.hex_b4.Def_Prove2MeSecondSmallestTerminalAvoidance

open Prove2MeSecondSmallestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondSmallestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 2 : ℝ) /
      scale (9*Real.sqrt 3/(16*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by sorry
