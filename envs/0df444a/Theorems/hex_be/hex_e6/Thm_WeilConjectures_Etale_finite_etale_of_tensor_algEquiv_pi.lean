-- Prove2me | Theorems.hex_be.hex_e6.Thm_WeilConjectures_Etale_finite_etale_of_tensor_algEquiv_pi
-- name    : WeilConjectures.Etale.finite_etale_of_tensor_algEquiv_pi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:35.652405+00:00
-- url     : https://prove2.me/theorems/bee65701-dada-558a-b265-393794010db4
-- title:
--   An algebra split after a faithfully flat base change is finite étale
-- statement:
--   Let $S$ be faithfully flat over $R$ and $B$ an $R$-algebra with $B\otimes_RS\cong S^r$ as $S$-algebras. Then $B$ is finite étale over $R$.
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Lemmas 23.25 (tag 02LA) and 23.31 (tag 02VN), p. 59–60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open TensorProduct

theorem WeilConjectures.Etale.finite_etale_of_tensor_algEquiv_pi (R B S : Type) [CommRing R] [CommRing B]
    [CommRing S] [Algebra R B] [Algebra R S] [Module.FaithfullyFlat R S] (r : ℕ) :
    letI : Algebra S (B ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    Nonempty ((B ⊗[R] S) ≃ₐ[S] (Fin r → S)) → Module.Finite R B ∧ Algebra.Etale R B := by sorry
