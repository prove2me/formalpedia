-- Prove2me | Theorems.hex_49.hex_3e.Thm_WeilConjectures_Etale_shriekCompIso_assoc_openImmersion
-- name    : WeilConjectures.Etale.shriekCompIso_assoc_openImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:13.179037+00:00
-- url     : https://prove2.me/theorems/493e3daa-6d5f-580b-87c3-53da404b2d04
-- title:
--   Associativity of the composition isomorphism of extension by zero along open immersions
-- statement:
--   For open immersions $b:W'\to W$, $\iota:W\to U$ and $j:U\to P$, the two identifications of $(b\circ\iota\circ j)_!$ with $j_!\iota_!b_!$ agree as natural transformations: $j_!$ applied to the inverse of $(b\circ\iota)_!\cong\iota_!b_!$, followed by the inverse of $((b\circ\iota)\circ j)_!\cong j_!(b\circ\iota)_!$ and the reassociation $((b\circ\iota)\circ j)_!=(b\circ(\iota\circ j))_!$, equals the associator of functors followed by $b_!$ whiskered with the inverse of $(\iota\circ j)_!\cong j_!\iota_!$ and the inverse of $(b\circ(\iota\circ j))_!\cong(\iota\circ j)_!b_!$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (compatibility of $f_!$ with composition); extension by zero along open immersions, SGA 4, tome 2, Exp. IV, 11.3.1. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekCompIso_assoc_openImmersion {W' W U P : Scheme.{0}} (b : W' ⟶ W) [IsOpenImmersion b] (ι : W ⟶ U)
    [IsOpenImmersion ι] (j : U ⟶ P) [IsOpenImmersion j] :
    Functor.whiskerRight (shriekCompIso b ι).inv (shriek j) ≫ (shriekCompIso (b ≫ ι) j).inv ≫
        eqToHom (by simp only [Category.assoc]) =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (shriek b) (shriekCompIso ι j).inv ≫
        (shriekCompIso b (ι ≫ j)).inv := by sorry
