-- Prove2me | Theorems.hex_90.hex_9b.Thm_Prove2MeCircularUpperHalfAllDegrees_every_degree
-- name    : Prove2MeCircularUpperHalfAllDegrees.every_degree
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:17.033654+00:00
-- url     : https://prove2.me/theorems/909b1df7-21e3-511c-a55d-2f3ee3664787
-- title:
--   Every integer degree at least eight occurs in the upper half
-- statement:
--   For every integer d≥8 there exists a finite simple graph of actual maximum degree d and circular chromatic index strictly between d+1/2 and d+1. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-remaining-deltas/REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CircularIndexAllDegrees.lean)
-- source:
--   Mazák and Zrubák, Section 8, degree-gap question, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_cf.hex_59.Def_Prove2MeCircularUpperHalfAllDegrees

open Prove2MeCircularUpperHalfAllDegrees

open scoped BigOperators

theorem Prove2MeCircularUpperHalfAllDegrees.every_degree (d : ℕ) (hd : 8 ≤ d) : UpperHalf d := by sorry
