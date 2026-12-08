-- Prove2me | Theorems.hex_60.hex_cf.Thm_Prove2MePrescribedParityCongestion_parity_packing_or_cover
-- name    : Prove2MePrescribedParityCongestion.parity_packing_or_cover
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:42.432977+00:00
-- url     : https://prove2.me/theorems/60cf828e-f238-5c86-9a3f-b846b2614c32
-- title:
--   Half-integral packing or uniform transversal with separate parities
-- statement:
--   For every positive t there is a bound f(t). For every finite simple graph with a matching of demands and a specified parity for each demand, either t different pairs have simultaneous simple paths with their prescribed parities and vertex congestion at most two, or at most f(t) vertices meet every eligible path, with terminals allowed. [Original source](https://arxiv.org/pdf/2609.26158#page=14) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-prescribed-parity-exact-one-marker/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-prescribed-parity-exact-one-marker/REVIEW.md)
-- source:
--   Shuyan Chen, Problem 6.5, second question, https://arxiv.org/pdf/2609.26158#page=14

import Definitions.hex_b8.hex_76.Def_Prove2MePrescribedParityCongestion

open Prove2MePrescribedParityCongestion

open scoped BigOperators

theorem Prove2MePrescribedParityCongestion.parity_packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
    ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k)
      (even : Fin k → Bool),
      (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
        (∀ j, Eligible even (P j)) ∧ ∀ v : Fin n, congestion P v ≤ 2) ∨
      ∃ S : Finset (Fin n), S.card ≤ bound ∧
        ∀ (i : Fin k) (p : Route G d i), Eligible even p →
          ∃ v ∈ S, v ∈ p.walk.support := by sorry
