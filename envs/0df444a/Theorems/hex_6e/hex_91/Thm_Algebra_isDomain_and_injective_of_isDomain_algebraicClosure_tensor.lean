-- Prove2me | Theorems.hex_6e.hex_91.Thm_Algebra_isDomain_and_injective_of_isDomain_algebraicClosure_tensor
-- name    : Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:06.619913+00:00
-- url     : https://prove2.me/theorems/6e914658-af2e-5894-8824-324da4c4d8d4
-- title:
--   Geometric integrality of a flat algebra gives integrality
-- statement:
--   Let $A$ be a domain with fraction field $K$ and $B$ a flat $A$-algebra with $\bar K\otimes_AB$ a domain. Then $B$ is a domain and $A\to B$ is injective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open TensorProduct

theorem Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor
    {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    IsDomain B ∧ Function.Injective (algebraMap A B) := by sorry
