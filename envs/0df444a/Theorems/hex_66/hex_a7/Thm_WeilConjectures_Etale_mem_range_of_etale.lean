-- Prove2me | Theorems.hex_66.hex_a7.Thm_WeilConjectures_Etale_mem_range_of_etale
-- name    : WeilConjectures.Etale.mem_range_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:58.035147+00:00
-- url     : https://prove2.me/theorems/66a76842-0494-5039-aea7-b4528a2e85b0
-- title:
--   Values of an étale algebra over a separably closed residue field
-- statement:
--   Let $R\to B$ be étale, $P$ a maximal ideal of $R$ with $R/P$ separably closed, $\chi:R/P\to\Omega$ a field map and $\psi:B\to\Omega$ compatible with $\chi$. Then $\psi(b)$ lies in the image of $\chi$ for every $b\in B$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

theorem WeilConjectures.Etale.mem_range_of_etale {R B Ω : Type} [CommRing R] [CommRing B] [Field Ω] [Algebra R B]
    [Algebra.Etale R B] (P : Ideal R) [P.IsMaximal]
    (hsc : @IsSepClosed (R ⧸ P) (Ideal.Quotient.field P))
    (χ : R ⧸ P →+* Ω) (ψ : B →+* Ω) (hψ : ψ.comp (algebraMap R B) = χ.comp (Ideal.Quotient.mk P))
    (b : B) : ψ b ∈ χ.range := by sorry
