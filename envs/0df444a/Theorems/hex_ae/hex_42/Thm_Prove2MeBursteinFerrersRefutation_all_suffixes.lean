-- Prove2me | Theorems.hex_ae.hex_42.Thm_Prove2MeBursteinFerrersRefutation_all_suffixes
-- name    : Prove2MeBursteinFerrersRefutation.all_suffixes
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:13:01.910244+00:00
-- url     : https://prove2.me/theorems/ae42fcc3-9f31-58a8-94f8-ebf31474f312
-- title:
--   Exact discrepancy for the empty descent-top fiber
-- statement:
--   For any suffix of length k, set h=k+3 and r=k+1. On the stated Ferrers board, there are h^r−1 traversals avoiding 231 direct-sum the suffix and h^r avoiding 312 direct-sum the suffix, within the fiber with empty descent-top set. [Original source](https://arxiv.org/html/2306.08065v6#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/burstein-descent-top-shape-wilf/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/burstein-descent-top-shape-wilf/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/burstein-descent-top-shape-wilf/FORMALIZATION.md)
-- source:
--   Alexander Burstein, Distribution of sets of descent tops and descent bottoms on restricted permutations, Conjectures 16 and 17, https://arxiv.org/html/2306.08065v6#S4

import Definitions.hex_57.hex_b6.Def_Prove2MeBursteinFerrersRefutation

open Prove2MeBursteinFerrersRefutation

open scoped BigOperators

theorem Prove2MeBursteinFerrersRefutation.all_suffixes (k : ℕ) (σ : Perm k) :
    fiberCount σ ![2,3,1] = (k+3)^(k+1)-1 ∧
      fiberCount σ ![3,1,2] = (k+3)^(k+1) := by sorry
