-- Prove2me | Theorems.hex_5e.hex_89.Thm_WeilConjectures_Etale_etale_fiber_of_isEtaleAt
-- name    : WeilConjectures.Etale.etale_fiber_of_isEtaleAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:53.864783+00:00
-- url     : https://prove2.me/theorems/5e89bc82-3169-5267-b62c-c1b978d28429
-- title:
--   The fibre at a field of an algebra étale along it is étale
-- statement:
--   Let $C$ be finitely presented over $R$ and $R\to F_d$ a map to a field. If $C$ is étale over $R$ at every prime contracting to the kernel of $R\to F_d$, then $F_d\otimes_RC$ is étale over $F_d$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

theorem WeilConjectures.Etale.etale_fiber_of_isEtaleAt (R C Fd : Type) [CommRing R] [CommRing C] [Field Fd]
    [Algebra R C] [Algebra R Fd] [Algebra.FinitePresentation R C]
    (h : ∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap R C) = RingHom.ker (algebraMap R Fd) →
      Algebra.IsEtaleAt R Q) :
    Algebra.Etale Fd (Fd ⊗[R] C) := by sorry
