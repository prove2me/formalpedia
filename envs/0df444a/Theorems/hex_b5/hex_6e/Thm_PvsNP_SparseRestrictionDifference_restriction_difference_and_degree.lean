-- Prove2me | Theorems.hex_b5.hex_6e.Thm_PvsNP_SparseRestrictionDifference_restriction_difference_and_degree
-- name    : PvsNP.SparseRestrictionDifference.restriction_difference_and_degree
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:09:09.886262+00:00
-- url     : https://prove2.me/theorems/b56ecbf2-35a2-5838-b204-3966f953dba2
-- title:
--   A block-restriction difference drops relative squarefree degree
-- statement:
--   Given a squarefree polynomial, compare its values at two fixed settings of the same low-coordinate block. Terms missing that block cancel. Each remaining term loses at least one low coordinate, so the degree bound for the remaining low coordinates drops by one. The theorem gives the exact factorization and the degree bound over any commutative ring.
-- source:
--   Relative-degree invariant for consecutive-address carry differences.

import Mathlib

theorem PvsNP.SparseRestrictionDifference.restriction_difference_and_degree {Index Scalar : Type*} [DecidableEq Index] [CommRing Scalar]
    (terms : Finset (Finset Index)) (coefficient : Finset Index → Scalar)
    (low frozen first second point : Finset Index) (degree : ℕ)
    (blockLow : frozen ⊆ low)
    (firstIn : first ⊆ frozen) (secondIn : second ⊆ frozen)
    (pointApart : Disjoint point frozen)
    (degreeBound : ∀ term ∈ terms, (term ∩ low).card ≤ degree + 1) :
    let monomial (term point : Finset Index) : Scalar := if term ⊆ point then 1 else 0
    ((∑ term ∈ terms, coefficient term * monomial term (point ∪ first)) -
      (∑ term ∈ terms, coefficient term * monomial term (point ∪ second)) =
      ∑ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
        coefficient term * (monomial (term ∩ frozen) first - monomial (term ∩ frozen) second) *
          monomial (term \ frozen) point) ∧
    (∀ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
      ((term \ frozen) ∩ low).card ≤ degree) := by sorry
