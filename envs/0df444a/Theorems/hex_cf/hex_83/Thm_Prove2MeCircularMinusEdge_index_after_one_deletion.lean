-- Prove2me | Theorems.hex_cf.hex_83.Thm_Prove2MeCircularMinusEdge_index_after_one_deletion
-- name    : Prove2MeCircularMinusEdge.index_after_one_deletion
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:04.315022+00:00
-- url     : https://prove2.me/theorems/cf83dd5d-1cb4-54d6-abff-0d57ff25d967
-- title:
--   Circular index equals the order after any one edge deletion
-- statement:
--   For every even integer d≥6 and every pair of distinct vertices u,v of K_(d+1), the graph obtained by deleting {u,v} has real circular chromatic index d+1. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-complete-minus-edge/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-complete-minus-edge/LEAN_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-complete-minus-edge/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Conjecture 2, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_93.hex_f4.Def_Prove2MeCircularMinusEdge

open Prove2MeCircularMinusEdge

open scoped BigOperators

theorem Prove2MeCircularMinusEdge.index_after_one_deletion (d : ℕ) (hd : 6 ≤ d) (he : Even d) (u v : Fin (d+1)) (hne : u ≠ v) :
    circleIndex (deleted (d+1) {s(u,v)}) = (d : ℝ)+1 := by sorry
