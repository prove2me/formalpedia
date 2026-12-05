-- Prove2me | Theorems.hex_a2.hex_12.Thm_WeilConjectures_Etale_exists_splitting_field_of_generic_etale
-- name    : WeilConjectures.Etale.exists_splitting_field_of_generic_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:23.953411+00:00
-- url     : https://prove2.me/theorems/a2121262-ab8a-5bdc-baec-dbbbd1fc9e6e
-- title:
--   A generically étale algebra splits over a finite separable extension
-- statement:
--   Let $F_2/F$ be finite separable, $A_2\to F_2$, and $D_0$ an $A_2$-algebra with $F_2\otimes_{A_2}D_0$ étale over $F_2$. There are a finite separable extension $F_3/F$ containing $F_2$ and $r\in\mathbb N$ with $F_3\otimes_{A_2}D_0\cong F_3^r$ as $F_3$-algebras.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped TensorProduct

theorem WeilConjectures.Etale.exists_splitting_field_of_generic_etale (F F₂ : Type) [Field F] [Field F₂] [Algebra F F₂]
    [FiniteDimensional F F₂] [Algebra.IsSeparable F F₂] (A₂ D₀ : Type) [CommRing A₂] [CommRing D₀]
    [Algebra A₂ F₂] [Algebra A₂ D₀] [Algebra.Etale F₂ (F₂ ⊗[A₂] D₀)] :
    ∃ (F₃ : Type) (_ : Field F₃) (_ : Algebra F₂ F₃) (_ : Algebra F F₃)
      (_ : IsScalarTower F F₂ F₃) (_ : Algebra A₂ F₃) (_ : IsScalarTower A₂ F₂ F₃),
      FiniteDimensional F F₃ ∧ Algebra.IsSeparable F F₃ ∧
      ∃ r : ℕ, Nonempty ((F₃ ⊗[A₂] D₀) ≃ₐ[F₃] (Fin r → F₃)) := by sorry
