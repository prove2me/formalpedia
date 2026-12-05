-- Prove2me | Theorems.hex_9a.hex_d1.Thm_WeilConjectures_Etale_topKappa_baseChange
-- name    : WeilConjectures.Etale.topKappa_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:45.212265+00:00
-- url     : https://prove2.me/theorems/9ad1e229-8baf-59e2-a658-a2d23f0e7a7b
-- title:
--   The projection onto the top Leray corner commutes with base change
-- statement:
--   For a cartesian square $(v_X,j',j,v_P)$ over an open immersion, a square $v_Pp=p'v$ and a diagram $E$ concentrated in degrees $\le e$, the truncation $j_!^+E_x\to(H^ej_!^+E_x)[-e]$ commutes with the base change isomorphism of $j_!$ (the pullback $v_P^*$ being exact) and with the identifications of cohomology.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_28.Def_WeilConjectures_Etale_TopKappaBaseChangeDefs

attribute [local instance] WeilConjectures.Etale.o3bc5iShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso topTruncationNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

theorem WeilConjectures.Etale.topKappa_baseChange (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℤ)
    [∀ x, ((E ⋙ pullPlus (shriek j)).obj x).IsLE e]
    [∀ x, (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj x).IsLE e] (x : D) :
    (pullPlus (smallEtalePullback v)).map ((derivedPush p).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((E ⋙ pullPlus (shriek j)).obj x) ≫
          (topTruncationNatIso (E ⋙ pullPlus (shriek j)) e).hom.app x)) ≫
      (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj
          ((DerivedCategory.Plus.homologyFunctor _ e).obj ((E ⋙ pullPlus (shriek j)).obj x))) ≫
      (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app
            ((DerivedCategory.Plus.homologyFunctor _ e).obj ((E ⋙ pullPlus (shriek j)).obj x)) ≫
          (DerivedCategory.Plus.singleFunctor _ e).map
            ((exactPlusHomologyNatIso (smallEtalePullback vP) e).inv.app
                ((E ⋙ pullPlus (shriek j)).obj x) ≫
              (DerivedCategory.Plus.homologyFunctor _ e).map
                ((shriekBaseChangePlus hj).hom.app (E.obj x)))) =
    (lerayShriekBaseChange hj wP).app (E.obj x) ≫
      (derivedPush p').map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app
            (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')).obj x) ≫
          (topTruncationNatIso ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ pullPlus (shriek j')) e).hom.app
            x) := by sorry
