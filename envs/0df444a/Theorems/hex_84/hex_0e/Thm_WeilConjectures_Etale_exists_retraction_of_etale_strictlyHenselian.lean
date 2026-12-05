-- Prove2me | Theorems.hex_84.hex_0e.Thm_WeilConjectures_Etale_exists_retraction_of_etale_strictlyHenselian
-- name    : WeilConjectures.Etale.exists_retraction_of_etale_strictlyHenselian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:22.919165+00:00
-- url     : https://prove2.me/theorems/840efb2b-3654-53b4-adca-b3de2fcbc550
-- title:
--   Retractions of étale algebras over a strictly henselian ring
-- statement:
--   Let $R$ be a strictly henselian local ring, $A$ an étale $R$-algebra and $\Omega$ a field which is an $R$-algebra with $\ker(R\to\Omega)$ the maximal ideal. Every $R$-algebra map $v:A\to\Omega$ is of the form $A\xrightarrow{\tau}R\to\Omega$ for an $R$-algebra map $\tau:A\to R$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.3 (tag 04GG), (7)–(8), p. 411–412. Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 02G7), p. 75–76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.exists_retraction_of_etale_strictlyHenselian {R A Ω : Type*} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Field Ω] [Algebra R Ω]
    (hΩ : ∀ r : R, algebraMap R Ω r = 0 ↔ r ∈ maximalIdeal R) (v : A →ₐ[R] Ω) :
    ∃ τ : A →ₐ[R] R, (Algebra.ofId R Ω).comp τ = v := by sorry
