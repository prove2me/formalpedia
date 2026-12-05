-- Prove2me | Theorems.hex_95.hex_56.Thm_Algebra_Etale_exists_lift_of_nilIdeal
-- name    : Algebra.Etale.exists_lift_of_nilIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:52.482606+00:00
-- url     : https://prove2.me/theorems/9556ff9a-2525-5c16-801c-67b22ba538e7
-- title:
--   Étale algebras lift along nil ideals
-- statement:
--   Let $B$ be an étale $R$-algebra, $A$ an $R$-algebra and $I\subseteq A$ an ideal consisting of nilpotent elements. Every $R$-algebra map $B\to A/I$ lifts to an $R$-algebra map $B\to A$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 138.17 (tag 07K4), p. 373. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option maxHeartbeats 400000

theorem Algebra.Etale.exists_lift_of_nilIdeal
    (R B A : Type u) [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra.Etale R B]
    (I : Ideal A) (hNil : ∀ x ∈ I, IsNilpotent x) (f : B →ₐ[R] A ⧸ I) :
    ∃ g : B →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp g = f := by sorry
