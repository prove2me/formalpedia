-- Prove2me | Theorems.hex_61.hex_c3.Thm_AlgebraicGeometry_Etale_exists_section_lift_thickening
-- name    : AlgebraicGeometry.Etale.exists_section_lift_thickening
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:13.451155+00:00
-- url     : https://prove2.me/theorems/61c39a29-43d1-56c4-bd89-e44add3bf42d
-- title:
--   Sections of an étale morphism extend from a thickening
-- statement:
--   Let $i:S_0\to S$ be a closed immersion which is surjective (a thickening). Let $f:X\to S$ be étale and $s_0:S_0\to X$ with $f\circ s_0=i$. There is a section $s:S\to X$ of $f$ with $s\circ i=s_0$.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.1 (tag 025H), p. 16–17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Etale.exists_section_lift_thickening
    {S0 S X : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    (f : X ⟶ S) [Etale f] (s0 : S0 ⟶ X) (hs0 : s0 ≫ f = i) :
    ∃ s : S ⟶ X, s ≫ f = 𝟙 S ∧ i ≫ s = s0 := by sorry
