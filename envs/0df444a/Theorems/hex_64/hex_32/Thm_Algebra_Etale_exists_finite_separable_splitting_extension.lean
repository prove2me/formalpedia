-- Prove2me | Theorems.hex_64.hex_32.Thm_Algebra_Etale_exists_finite_separable_splitting_extension
-- name    : Algebra.Etale.exists_finite_separable_splitting_extension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:53.176569+00:00
-- url     : https://prove2.me/theorems/64326a0a-6121-514a-94fc-ad68117bb206
-- title:
--   Étale algebras over a field split over a finite separable extension
-- statement:
--   Let $A$ be an étale $K$-algebra. There is a finite separable subextension $L$ of the separable closure of $K$ with $L\otimes_KA\cong L^{\dim_KA}$ as $L$-algebras.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open scoped TensorProduct
universe u v

theorem Algebra.Etale.exists_finite_separable_splitting_extension
    (K : Type u) (A : Type v)
    [hFieldK : Field K] [hRingA : CommRing A] [hAlgebraKA : Algebra K A]
    [hEtaleKA : Algebra.Etale K A] :
    ∃ L : IntermediateField K (SeparableClosure K),
      Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      Nonempty ((L ⊗[K] A) ≃ₐ[L] (Fin (Module.finrank K A) → L)) := by sorry
