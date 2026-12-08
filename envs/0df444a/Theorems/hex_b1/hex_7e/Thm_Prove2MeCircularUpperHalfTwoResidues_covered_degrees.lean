-- Prove2me | Theorems.hex_b1.hex_7e.Thm_Prove2MeCircularUpperHalfTwoResidues_covered_degrees
-- name    : Prove2MeCircularUpperHalfTwoResidues.covered_degrees
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:42.354073+00:00
-- url     : https://prove2.me/theorems/b17e6b95-cb49-5208-a6f2-8fd8f37ad6f8
-- title:
--   All even degrees from eight and degrees congruent to one from 21
-- statement:
--   Every even d≥8 and every d≥21 that is one modulo four occurs as the maximum degree of a graph with index strictly in the upper half of [d,d+1]. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-2-mod-4/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Section 8, remark after Problem 7, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_1b.hex_81.Def_Prove2MeCircularUpperHalfTwoResidues

open Prove2MeCircularUpperHalfTwoResidues

open scoped BigOperators

theorem Prove2MeCircularUpperHalfTwoResidues.covered_degrees :
    (∀ d : ℕ, 8 ≤ d → Even d → UpperHalf d) ∧
    (∀ d : ℕ, 21 ≤ d → d%4=1 → UpperHalf d) := by sorry
