-- Prove2me | Theorems.hex_aa.hex_65.Thm_Algebra_exists_primitive_of_etale_aeval
-- name    : Algebra.exists_primitive_of_etale_aeval
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:00.575181+00:00
-- url     : https://prove2.me/theorems/aa65e48c-3353-5af6-af62-92b910e0d36f
-- title:
--   Fraction fields of étale coordinate algebras are finite separable and monogenic
-- statement:
--   Let $A\subseteq B$ be domains (fraction fields $K$, $L$) and $t_1,\dots,t_d\in B$ with $A[x_1,\dots,x_d]\to B$ étale. Then the images of the $t_i$ in $L$ are algebraically independent over $K$, and there is $\alpha\in L$, algebraic over $K(t_1,\dots,t_d)$, with $L=K(t_1,\dots,t_d,\alpha)$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.2 (tag 00U9), p. 382. Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 27.5 (tag 0559), proof, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem Algebra.exists_primitive_of_etale_aeval
    {A B K L : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A L] [IsScalarTower A B L] [Algebra K L] [IsScalarTower A K L]
    {d : ℕ} (t : Fin d → B) (ht : (MvPolynomial.aeval (R := A) t).toRingHom.Etale) :
    AlgebraicIndependent K (fun i => algebraMap B L (t i)) ∧
      ∃ α : L, (∃ Q : Polynomial (MvPolynomial (Fin d) K), Q ≠ 0 ∧
        Q.eval₂ (MvPolynomial.aeval (fun i => algebraMap B L (t i))).toRingHom α = 0) ∧
        IntermediateField.adjoin K (insert α (Set.range fun i => algebraMap B L (t i))) = ⊤ := by sorry
