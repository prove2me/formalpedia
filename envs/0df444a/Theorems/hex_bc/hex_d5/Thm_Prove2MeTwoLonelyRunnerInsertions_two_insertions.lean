-- Prove2me | Theorems.hex_bc.hex_d5.Thm_Prove2MeTwoLonelyRunnerInsertions_two_insertions
-- name    : Prove2MeTwoLonelyRunnerInsertions.two_insertions
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:50:37.742497+00:00
-- url     : https://prove2.me/theorems/bcd57932-f511-54a6-b675-75c4188aa865
-- title:
--   Common good time for every pair of positive integer speeds
-- statement:
--   For every p≥3 and every two positive integer speeds b,c there is t in [1/(p+2),1/p] at which both bt and ct have distance at least 1/(p+2) to the nearest integer. [Original source](https://zenodo.org/records/8275490) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lonely-runner-two-insertions/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/LonelinessTwoInsertions.lean)
-- source:
--   Goddyn and Wong, Tight instances of the lonely runner, simultaneous acceleration family, https://zenodo.org/records/8275490

import Definitions.hex_c0.hex_59.Def_Prove2MeTwoLonelyRunnerInsertions

open Prove2MeTwoLonelyRunnerInsertions

open scoped BigOperators

theorem Prove2MeTwoLonelyRunnerInsertions.two_insertions (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) := by sorry
