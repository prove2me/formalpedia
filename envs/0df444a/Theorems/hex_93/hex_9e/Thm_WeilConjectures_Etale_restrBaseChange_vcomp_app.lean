-- Prove2me | Theorems.hex_93.hex_9e.Thm_WeilConjectures_Etale_restrBaseChange_vcomp_app
-- name    : WeilConjectures.Etale.restrBaseChange_vcomp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:09.013375+00:00
-- url     : https://prove2.me/theorems/939ec6e6-1c82-5729-8744-e28169d3b7e7
-- title:
--   The restriction base change map is transitive for vertical composition
-- statement:
--   For stacked commutative squares $w_1$, $w_2$ with étale verticals and the composite $w$, the restriction base change map of $w$ is obtained from those of $w_1$ and $w_2$ through the composition isomorphisms of derived pushforwards.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, Proposition 4.4, p. 59. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

theorem WeilConjectures.Etale.restrBaseChange_vcomp_app [Etale gX] [Etale gY] [Etale g] (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g)
    (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr g)).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (restrBaseChange w₂).app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((restrBaseChange w₁).app K) =
      (restrBaseChange w).app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((pullPlus (restr gX)).obj K) := by sorry
