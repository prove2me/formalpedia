-- Prove2me | Theorems.hex_74.hex_3c.Thm_Prove2MeCircularUpperHalfTwoResidues_insertion_families
-- name    : Prove2MeCircularUpperHalfTwoResidues.insertion_families
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:06.538559+00:00
-- url     : https://prove2.me/theorems/743c1eff-f548-5605-b048-8c4de13b901b
-- title:
--   Exact indices in the one- and two-block families
-- statement:
--   For each g≥7 there is a simple graph on 6g+1 vertices with maximum degree 4g+2 and circular index 4g+2+2/3. For each g≥6 there is such a graph with maximum degree 4g+1 and index 4g+1+2/3. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-2-mod-4/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Section 8, remark after Problem 7, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_1b.hex_81.Def_Prove2MeCircularUpperHalfTwoResidues

open Prove2MeCircularUpperHalfTwoResidues

open scoped BigOperators

theorem Prove2MeCircularUpperHalfTwoResidues.insertion_families :
    (∀ g : ℕ, 7 ≤ g → ExistsWithIndex (6*g+1) (4*g+2) (4*(g : ℝ)+2+2/3)) ∧
    (∀ g : ℕ, 6 ≤ g → ExistsWithIndex (6*g+1) (4*g+1) (4*(g : ℝ)+1+2/3)) := by sorry
