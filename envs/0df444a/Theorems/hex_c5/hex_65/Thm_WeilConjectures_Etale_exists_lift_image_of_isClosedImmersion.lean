-- Prove2me | Theorems.hex_c5.hex_65.Thm_WeilConjectures_Etale_exists_lift_image_of_isClosedImmersion
-- name    : WeilConjectures.Etale.exists_lift_image_of_isClosedImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:17.209071+00:00
-- url     : https://prove2.me/theorems/c5654e7c-73f3-5020-b9f5-ae66ca7d1052
-- title:
--   A morphism factoring through a closed immersion factors through its scheme-theoretic image
-- statement:
--   Let $f:W\to Y$ factor as $gc$ with $c:Z\to Y$ a closed immersion. Then the scheme-theoretic image of $f$ maps to $Z$ compatibly with $c$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.exists_lift_image_of_isClosedImmersion {W Y Z : Scheme.{0}} (f : W ⟶ Y) (c : Z ⟶ Y)
    [IsClosedImmersion c] (g : W ⟶ Z) (h : g ≫ c = f) :
    ∃ l : f.image ⟶ Z, l ≫ c = f.imageι := by sorry
