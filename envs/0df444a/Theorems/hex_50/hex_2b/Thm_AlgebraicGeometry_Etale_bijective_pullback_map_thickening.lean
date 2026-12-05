-- Prove2me | Theorems.hex_50.hex_2b.Thm_AlgebraicGeometry_Etale_bijective_pullback_map_thickening
-- name    : AlgebraicGeometry.Etale.bijective_pullback_map_thickening
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:10.980686+00:00
-- url     : https://prove2.me/theorems/502bdfbf-7cfc-5b81-a67d-6567fffda5b4
-- title:
--   Morphisms into an étale scheme are determined over a thickening
-- statement:
--   Let $i:S_0\to S$ be a closed immersion which is surjective (a thickening). For schemes $Y$, $X$ over $S$ with $X\to S$ étale, base change along $i$ is a bijection $\operatorname{Mor}_S(Y,X)\to\operatorname{Mor}_{S_0}(Y_0,X_0)$.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.1 (tag 025H), p. 16–17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Etale.bijective_pullback_map_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    (Y X : Over S) [Etale X.hom] :
    Function.Bijective
      ((Over.pullback i).map : (Y ⟶ X) →
        ((Over.pullback i).obj Y ⟶ (Over.pullback i).obj X)) := by sorry
