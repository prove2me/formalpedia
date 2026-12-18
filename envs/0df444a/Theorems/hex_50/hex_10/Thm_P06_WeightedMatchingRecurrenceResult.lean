-- Prove2me | Theorems.hex_50.hex_10.Thm_P06_WeightedMatchingRecurrenceResult
-- name    : P06_WeightedMatchingRecurrenceResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:56:50.474729+00:00
-- url     : https://prove2.me/theorems/5010acec-02b9-5368-97d4-eab9a5500b45
-- title:
--   Least-vertex recurrence for weighted matching sums
-- statement:
--   For a finite ordered vertex type, a finite subset S, and its least vertex a, the weighted matching sum on S splits into two disjoint cases. If a is unmatched, its diagonal weight multiplies the matching sum on S without a. If a is paired with b, then b is a strictly larger vertex of S; the edge contributes M(a,b)M(b,a), and the remaining matching sum is on S with both endpoints erased. The edge branch is summed over the same ambient type and is zero for indices outside S.erase a. This identity holds over any commutative semiring and does not require symmetry or characteristic two.
-- source:
--   A formalized weighted matching partition and restriction argument for the P06 determinant-matching component; no originality claim.

import Definitions.hex_8c.hex_01.Def_P06_WeightedMatchingLeastVertexRecurrence
open P06WeightedMatching

theorem P06_WeightedMatchingRecurrenceResult {α R : Type} [Fintype α] [DecidableEq α] [LinearOrder α] [CommSemiring R]
    (diag : α → R) (M : α → α → R) (S : Finset α) (a : α)
    (ha : a ∈ S) (hleast : ∀ x ∈ S, a ≤ x)
    [Fintype (MatchingOn S)] :
    (∑ m : MatchingOn S, matchingWeightOn diag M S m) =
      diag a * ∑ m : MatchingOn (S.erase a),
        matchingWeightOn diag M (S.erase a) m +
      ∑ b : α, if hb : b ∈ S.erase a then
        if hlt : a < b then
          M a b * M b a *
            ∑ m : matchingOnErasePair S a b,
              matchingWeightOn diag M ((S.erase a).erase b) m
        else 0
      else 0 := by sorry
