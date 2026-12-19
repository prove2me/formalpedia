-- Prove2me | Theorems.hex_c1.hex_0b.Thm_Prove2MeClawPathPerfect_claw_counterexample
-- name    : Prove2MeClawPathPerfect.claw_counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:13:22.897153+00:00
-- url     : https://prove2.me/theorems/c10bf69c-4223-56cf-ac48-122868bea5af
-- title:
--   Claw-free counterexample at chromatic number four
-- statement:
--   There exists a finite graph with no induced claw, chromatic number four, and maximum induced chromatic number of a simple-path vertex set equal to three. [Original source](https://arxiv.org/html/2506.19100v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-claw-free-path-perfect/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-claw-free-path-perfect/REVIEW.md)
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, Problem 7.1, https://arxiv.org/html/2506.19100v1#S7

import Definitions.hex_54.hex_f7.Def_Prove2MeClawPathPerfect

open Prove2MeClawPathPerfect

open scoped BigOperators

theorem Prove2MeClawPathPerfect.claw_counterexample  :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (¬ Induces G claw) ∧
      G.chromaticNumber = 4 ∧ pathSpan G = 3 := by sorry
