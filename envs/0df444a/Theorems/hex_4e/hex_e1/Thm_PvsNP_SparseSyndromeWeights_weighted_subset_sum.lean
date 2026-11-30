-- Prove2me | Theorems.hex_4e.hex_e1.Thm_PvsNP_SparseSyndromeWeights_weighted_subset_sum
-- name    : PvsNP.SparseSyndromeWeights.weighted_subset_sum
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T17:45:52.245029+00:00
-- url     : https://prove2.me/theorems/4ee13a15-ffbf-492d-9b55-067624930988
-- title:
--   Weighted subset transform as a sum of factored input contributions
-- statement:
--   For a finite ground set, form a Boolean subset transform by summing input values over all subsets of each term. The weighted total over terms containing a required set equals the sum of one factored contribution per input value. Its forced coordinates are the union of the input support and the required set. Each other coordinate contributes a factor one plus its weight. The identity holds in every commutative semiring.
-- source:
--   Factorization of streaming finite-field syndromes for sparse algebraic normal forms.

import Mathlib

theorem PvsNP.SparseSyndromeWeights.weighted_subset_sum {Index Scalar : Type*} [DecidableEq Index] [CommSemiring Scalar] (values : Finset Index → Scalar) (weight : Index → Scalar)
    {required upper : Finset Index} (valid : required ⊆ upper) :
    (∑ term ∈ Finset.Icc required upper,
      (∑ point ∈ term.powerset, values point) * ∏ i ∈ term, weight i) =
    ∑ point ∈ upper.powerset,
      values point * (∏ i ∈ point ∪ required, weight i) *
        ∏ i ∈ upper \ (point ∪ required), (1 + weight i) := by sorry
