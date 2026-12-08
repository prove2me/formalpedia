-- Prove2me | Theorems.hex_cf.hex_f3.Thm_Prove2MeStackSortingPassCount_count_at_most_n_minus_five
-- name    : Prove2MeStackSortingPassCount.count_at_most_n_minus_five
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:14.480628+00:00
-- url     : https://prove2.me/theorems/cff3e4eb-5c74-5675-b6c9-432f15126da5
-- title:
--   Exact formula at every order n≥8
-- statement:
--   For every n≥8, sixty times the number of permutations sorted within n−5 West stack passes is (n−5)! times 60n⁵−600n⁴+506n³+11241n²−38369n+34236. [Original source](https://arxiv.org/abs/0812.0143v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/claesson-dukes-steingrimsson-stack-sorting/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/claesson-dukes-steingrimsson-stack-sorting/AUDIT.md)
-- source:
--   Claesson, Dukes and Steingrímsson, Permutations sortable by n−4 passes through a stack, Conjecture 2.4, https://arxiv.org/abs/0812.0143v2

import Definitions.hex_5d.hex_c7.Def_Prove2MeStackSortingPassCount

open Prove2MeStackSortingPassCount

open scoped BigOperators

theorem Prove2MeStackSortingPassCount.count_at_most_n_minus_five (n : ℕ) (hn : 8 ≤ n) :
    (60 : ℤ) * sortedCount n (n - 5) =
      ((n - 5).factorial : ℤ) * countPolynomial n := by sorry
