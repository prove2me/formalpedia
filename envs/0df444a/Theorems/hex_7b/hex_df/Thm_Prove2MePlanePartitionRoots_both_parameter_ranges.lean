-- Prove2me | Theorems.hex_7b.hex_df.Thm_Prove2MePlanePartitionRoots_both_parameter_ranges
-- name    : Prove2MePlanePartitionRoots.both_parameter_ranges
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:41:29.489522+00:00
-- url     : https://prove2.me/theorems/7bdf50e3-74b0-5f09-b363-b09ed9c24a78
-- title:
--   Both real-parameter clauses
-- statement:
--   The successive roots decrease strictly at every n≥1 when x>5, and at every n≥6 when x≥1. [Original source](https://arxiv.org/abs/2601.11226) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/FORMALIZATION.md)
-- source:
--   Heim and Neuhauser, Polynomization of Sun’s conjecture, Conjecture 1, https://arxiv.org/abs/2601.11226

import Definitions.hex_f5.hex_30.Def_Prove2MePlanePartitionRoots

open Prove2MePlanePartitionRoots

open scoped BigOperators

theorem Prove2MePlanePartitionRoots.both_parameter_ranges (x : ℝ) (n : ℕ)
    (_h : (5 < x ∧ 1 ≤ n) ∨ (1 ≤ x ∧ 6 ≤ n)) :
    root x (n+1) < root x n := by sorry
