-- Prove2me | Theorems.hex_c5.hex_e2.Thm_Prove2MePlanePartitionTuran_strict_turan
-- name    : Prove2MePlanePartitionTuran.strict_turan
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:43:04.907105+00:00
-- url     : https://prove2.me/theorems/c5e2c2b7-49b9-5549-b108-79849dcaeae5
-- title:
--   The strict inequality at every real parameter x≥1 and n≥12
-- statement:
--   The product of the coefficients at n−1 and n+1 is strictly smaller than the square of the coefficient at n, for every real x≥1 and every natural n≥12. [Original source](https://doi.org/10.1007/s00026-022-00604-4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-troeger-plane-partition-turan/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-troeger-plane-partition-turan/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-troeger-plane-partition-turan/FORMALIZATION.md)
-- source:
--   Heim, Neuhauser and Tröger, Inequalities for Plane Partitions, Conjecture 2, https://doi.org/10.1007/s00026-022-00604-4

import Definitions.hex_cd.hex_3a.Def_Prove2MePlanePartitionTuran

open Prove2MePlanePartitionTuran

open scoped BigOperators

theorem Prove2MePlanePartitionTuran.strict_turan (x : ℝ) (n : ℕ) (_hx : 1 ≤ x) (_hn : 12 ≤ n) :
    coefficient x (n-1)*coefficient x (n+1) < (coefficient x n)^2 := by sorry
