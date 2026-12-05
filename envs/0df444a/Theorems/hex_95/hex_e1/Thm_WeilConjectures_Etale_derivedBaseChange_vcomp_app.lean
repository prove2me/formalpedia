-- Prove2me | Theorems.hex_95.hex_e1.Thm_WeilConjectures_Etale_derivedBaseChange_vcomp_app
-- name    : WeilConjectures.Etale.derivedBaseChange_vcomp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:47.591363+00:00
-- url     : https://prove2.me/theorems/95e15db6-f497-531b-b18b-b9d5998c5770
-- title:
--   Vertical composition of derived base change maps, componentwise
-- statement:
--   Componentwise form of `derivedBaseChange_vcomp` at $K\in D^+(X)$: $g^*$ of $R(qr)_*K\cong Rq_*Rr_*K$, followed by the base change map of $w_2$ at $Rr_*K$ and $Rq'_*$ of that of $w_1$ at $K$, equals the base change map of $w$ at $K$ followed by $R(q'r')_*\cong Rq'_*Rr'_*$.
--   `derivedBaseChange w` is the derived base change map $g^*Rf_*\to Rf'_*g'^*$ of a commutative square $w:g'f=f'g$ (Lipman's form (a)), and `derivedPushCompositionNatIso r q` the isomorphism $R(qr)_*\cong Rq_*Rr_*$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, Proposition 4.4, p. 59; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Remark 21.19.4 (tag 0E46), p. 38; J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.11 (compatibility of mates with vertical composition), pp. 10–11; J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.2.5 and its proof, pp. 22–24 (exchange structures obtained by adjunction). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

theorem WeilConjectures.Etale.derivedBaseChange_vcomp_app (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g)
    (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPull g).map ((derivedPushCompositionNatIso r q).hom.app K) ≫
        (derivedBaseChange w₂).app ((derivedPush r).obj K) ≫
          (derivedPush q').map ((derivedBaseChange w₁).app K) =
      (derivedBaseChange w).app K ≫
        (derivedPushCompositionNatIso r' q').hom.app ((derivedPull gX).obj K) := by sorry
