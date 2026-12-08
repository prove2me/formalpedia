-- Prove2me | Theorems.hex_4e.hex_fa.Thm_Prove2MeErdos85AffinePolarityBarrier_affine_deletion_barrier
-- name    : Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:56.876487+00:00
-- url     : https://prove2.me/theorems/4efa29cf-8a8d-5c39-8a4f-3bb094c269e5
-- title:
--   Every regular four-cycle-free graph requires superlinear deletion distance
-- statement:
--   Let F be a finite field with q=2^k≥1024 elements. For every q-regular simple graph G on F×F without four-cycles, the number of edges of the graph b+d=ac missing from G is strictly greater than q^(3/2)/100. [Original source](https://www.erdosproblems.com/85) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-85-four-cycle-threshold/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-85-four-cycle-threshold/AUDIT.md)
-- source:
--   Erdős Problem 85, regular candidates and affine polarity partial theorem, https://www.erdosproblems.com/85

import Definitions.hex_51.hex_c1.Def_Prove2MeErdos85AffinePolarityBarrier

open Prove2MeErdos85AffinePolarityBarrier

open scoped BigOperators

theorem Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier {F : Type*} [Field F] [Fintype F] (k : ℕ) (hF : Fintype.card F=2^k)
    (hq : 1024 ≤ Fintype.card F) (G : SimpleGraph (F × F))
    (hreg : ∀ x, Set.ncard (G.neighborSet x)=Fintype.card F) (hfree : FourCycleFree G) :
    (Fintype.card F : ℝ)^((3 : ℝ)/2)/100 <
      (Set.ncard ((polarity F).edgeSet \ G.edgeSet) : ℝ) := by sorry
