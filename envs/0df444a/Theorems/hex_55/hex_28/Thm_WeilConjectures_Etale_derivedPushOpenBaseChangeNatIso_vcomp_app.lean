-- Prove2me | Theorems.hex_55.hex_28.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_vcomp_app
-- name    : WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_vcomp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:54.513876+00:00
-- url     : https://prove2.me/theorems/5528e06d-5d7a-5450-bf21-8df08438ac72
-- title:
--   The derived open base change isomorphism is transitive for vertical composition
-- statement:
--   For stacked cartesian squares $H_1:(g_X,r',r,g_Y)$, $H_2:(g_Y,q',q,g)$ with open immersions $g_X$, $g_Y$, $g$, the derived open base change isomorphism of the pasted square is $g^*R(qr)_*\cong g^*Rq_*Rr_*$, the isomorphism for $H_2$ at $Rr_*K$, $Rq'_*$ of the one for $H_1$, and $Rq'_*Rr'_*\cong R(q'r')_*$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, Proposition 4.4, p. 59. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso derivedPushOpenBaseChangeNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

theorem WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_vcomp_app [IsOpenImmersion gX] [IsOpenImmersion gY]
    [IsOpenImmersion g] (H₁ : IsPullback gX r' r gY) (H₂ : IsPullback gY q' q g)
    (H : IsPullback gX (r' ≫ q') (r ≫ q) g)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr g)).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (derivedPushOpenBaseChangeNatIso gY q' q g H₂).hom.app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((derivedPushOpenBaseChangeNatIso gX r' r gY H₁).hom.app K) =
      (derivedPushOpenBaseChangeNatIso gX (r' ≫ q') (r ≫ q) g H).hom.app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((pullPlus (restr gX)).obj K) := by sorry
