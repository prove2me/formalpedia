-- Prove2me | Theorems.hex_4d.hex_a1.Thm_Prove2MeSoukupMatchingComponents_leaf_obstruction
-- name    : Prove2MeSoukupMatchingComponents.leaf_obstruction
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:55:32.509012+00:00
-- url     : https://prove2.me/theorems/4da159f5-2ff9-537c-8ec8-be81044c1a40
-- title:
--   The only unmatchable pair with nonisolated endpoints has one common sole neighbor
-- statement:
--   For distinct x,y in the first shore, assume each has a neighbor. Their pair is unmatchable exactly when both have the same unique neighbor. [Original source](https://arxiv.org/html/2610.08027v1#S1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/COMPONENTS.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/REVIEW.md)
-- source:
--   Soukup, Problem 1.4, ZFC matching-component lemma, https://arxiv.org/html/2610.08027v1#S1

import Definitions.hex_3d.hex_4d.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

open scoped BigOperators

theorem Prove2MeSoukupMatchingComponents.leaf_obstruction {L U : Type*} (R : L → U → Prop) (x y : L) (hxy : x ≠ y)
    (hx : ∃ u, R x u) (hy : ∃ u, R y u) :
    ¬ Matchable R (.inl ⟨(x,y),hxy⟩) ↔
      ∃ u : U, R x u ∧ R y u ∧ ∀ v, R x v ∨ R y v → v=u := by sorry
