-- Prove2me | Theorems.hex_ad.hex_d6.Thm_Prove2MePlanePartitionRoots_sharp_first_comparison
-- name    : Prove2MePlanePartitionRoots.sharp_first_comparison
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:41:51.948705+00:00
-- url     : https://prove2.me/theorems/add6c76d-9c5e-5a64-8147-cac142f9a539
-- title:
--   The exact threshold at the first index
-- statement:
--   Among positive real parameters, the second root is strictly smaller than the first exactly when x>5. [Original source](https://arxiv.org/abs/2601.11226) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/heim-neuhauser-plane-partition-polynomization/FORMALIZATION.md)
-- source:
--   Heim and Neuhauser, Polynomization of Sun’s conjecture, Conjecture 1, https://arxiv.org/abs/2601.11226

import Definitions.hex_f5.hex_30.Def_Prove2MePlanePartitionRoots

open Prove2MePlanePartitionRoots

open scoped BigOperators

theorem Prove2MePlanePartitionRoots.sharp_first_comparison (x : ℝ) (_hx : 0 < x) : root x 2 < root x 1 ↔ 5 < x := by sorry
