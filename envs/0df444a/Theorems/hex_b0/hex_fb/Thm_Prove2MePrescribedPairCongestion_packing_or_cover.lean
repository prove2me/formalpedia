-- Prove2me | Theorems.hex_b0.hex_fb.Thm_Prove2MePrescribedPairCongestion_packing_or_cover
-- name    : Prove2MePrescribedPairCongestion.packing_or_cover
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:33.708033+00:00
-- url     : https://prove2.me/theorems/b0fb5bd1-21bd-5af9-9644-9c24b3dee30f
-- title:
--   Half-integral packing or uniform transversal
-- statement:
--   For every positive integer t there is a bound f(t). For every finite simple graph and every matching of prescribed pairs, either t different pairs admit simultaneous simple paths with no vertex on more than two paths, or at most f(t) vertices meet every simple path joining a prescribed pair. The transversal may include terminals. [Original source](https://arxiv.org/pdf/2609.26158#page=14) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-parity-free-exact-one-marker/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-parity-free-exact-one-marker/REVIEW.md)
-- source:
--   Shuyan Chen, Problem 6.5, first question, https://arxiv.org/pdf/2609.26158#page=14

import Definitions.hex_cb.hex_ba.Def_Prove2MePrescribedPairCongestion

open Prove2MePrescribedPairCongestion

open scoped BigOperators

theorem Prove2MePrescribedPairCongestion.packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
  ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k),
    (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
      ∀ v : Fin n, congestion P v ≤ 2) ∨
    ∃ S : Finset (Fin n), S.card ≤ bound ∧
      ∀ (i : Fin k) (p : Route G d i), ∃ v ∈ S, v ∈ p.walk.support := by sorry
