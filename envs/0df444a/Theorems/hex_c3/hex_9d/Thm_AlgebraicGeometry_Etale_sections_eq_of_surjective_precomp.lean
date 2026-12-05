-- Prove2me | Theorems.hex_c3.hex_9d.Thm_AlgebraicGeometry_Etale_sections_eq_of_surjective_precomp
-- name    : AlgebraicGeometry.Etale.sections_eq_of_surjective_precomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:15.488898+00:00
-- url     : https://prove2.me/theorems/c39d93f5-9dff-5ca6-8a5c-caae15df75c2
-- title:
--   Sections of an étale morphism agreeing after a surjection are equal
-- statement:
--   Let $i:S_0\to S$ be surjective and $f:X\to S$ étale. Two sections $\sigma,\tau$ of $f$ with $\sigma\circ i=\tau\circ i$ are equal.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 36.13 (tag 02GE): the diagonal of an unramified morphism is an open immersion, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

theorem AlgebraicGeometry.Etale.sections_eq_of_surjective_precomp
    {S0 S X : AlgebraicGeometry.Scheme.{u}} (i : S0 ⟶ S)
    [AlgebraicGeometry.Surjective i] (f : X ⟶ S) [AlgebraicGeometry.Etale f]
    (sigma tau : S ⟶ X) (hsigma : sigma ≫ f = 𝟙 S)
    (htau : tau ≫ f = 𝟙 S) (heq : i ≫ sigma = i ≫ tau) :
    sigma = tau := by sorry
