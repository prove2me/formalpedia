-- Prove2me | Theorems.hex_4b.hex_9b.Thm_PvsNP_BooleanSquarefreeWitness_sparse_assignments_determine_coefficients
-- name    : PvsNP.BooleanSquarefreeWitness.sparse_assignments_determine_coefficients
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:47:05.354144+00:00
-- url     : https://prove2.me/theorems/4b9b3894-4863-5a9a-b232-43a8b3f699f0
-- title:
--   Sparse Boolean assignments determine every degree-bounded squarefree coefficient
-- statement:
--   Let two squarefree coefficient families take values in an additive commutative group and vanish at any monomial whose support size exceeds d. Interpret a Boolean assignment by its finite set of one positions. Its value is the sum of the coefficients of all subsets of that set. If the two families take equal values on every assignment with at most d ones, prove that all their coefficients coincide.
-- source:
--   Sparse-assignment specialization of Möbius inversion on the Boolean subset lattice.

import Mathlib

set_option autoImplicit false

theorem PvsNP.BooleanSquarefreeWitness.sparse_assignments_determine_coefficients {I R : Type} [DecidableEq I] [AddCommGroup R]
    (first second : Finset I → R) (degree : ℕ)
    (firstSmall : ∀ support, degree < support.card → first support = 0)
    (secondSmall : ∀ support, degree < support.card → second support = 0)
    (same : ∀ active : Finset I, active.card ≤ degree →
      (∑ support ∈ active.powerset, first support) =
        ∑ support ∈ active.powerset, second support) :
    first = second := by sorry
