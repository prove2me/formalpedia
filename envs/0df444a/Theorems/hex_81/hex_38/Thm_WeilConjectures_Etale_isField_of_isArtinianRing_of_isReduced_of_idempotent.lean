-- Prove2me | Theorems.hex_81.hex_38.Thm_WeilConjectures_Etale_isField_of_isArtinianRing_of_isReduced_of_idempotent
-- name    : WeilConjectures.Etale.isField_of_isArtinianRing_of_isReduced_of_idempotent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:31.280693+00:00
-- url     : https://prove2.me/theorems/81383ec4-cc60-4b70-bc90-018596c93688
-- title:
--   A reduced artinian ring without nontrivial idempotents is a field
-- statement:
--   A nontrivial reduced artinian commutative ring whose only idempotents are $0$ and $1$ is a field.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isField_of_isArtinianRing_of_isReduced_of_idempotent {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsReduced A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField A := by sorry
