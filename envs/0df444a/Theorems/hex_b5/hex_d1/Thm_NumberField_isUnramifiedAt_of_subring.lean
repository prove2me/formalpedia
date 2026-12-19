-- Prove2me | Theorems.hex_b5.hex_d1.Thm_NumberField_isUnramifiedAt_of_subring
-- name    : NumberField.isUnramifiedAt_of_subring
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T01:17:36.072249+00:00
-- url     : https://prove2.me/theorems/b5d1666b-c662-5d09-950a-597e1537fd8c
-- title:
--   Unramified at a subring prime with same fraction field implies unramified in the integers
-- statement:
--   Let L be a number field and B a subring of its ring of integers with fraction field L (every element of L is a quotient of elements of B). If B is unramified over Z at the prime q=P intersect B, then O_L is unramified over Z at P. Proof: B_q is a Noetherian local domain with principal nonzero maximal ideal (l B_q), hence a DVR, hence integrally closed, hence equal to (O_L)_P.
-- source:
--   child lemma of NumberField.isUnramifiedIn_sup

import Mathlib
open NumberField

theorem NumberField.isUnramifiedAt_of_subring (L : Type*) [Field L] [NumberField L]
    (B : Subalgebra ℤ (𝓞 L)) (hB : ∀ x : L, ∃ a b : B, (b : 𝓞 L) ≠ 0 ∧ x * ((b : 𝓞 L) : L) = ((a : 𝓞 L) : L))
    (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)] :
    Algebra.IsUnramifiedAt ℤ P := by sorry
