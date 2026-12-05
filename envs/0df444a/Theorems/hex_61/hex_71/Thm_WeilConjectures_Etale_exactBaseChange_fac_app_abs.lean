-- Prove2me | Theorems.hex_61.hex_71.Thm_WeilConjectures_Etale_exactBaseChange_fac_app_abs
-- name    : WeilConjectures.Etale.exactBaseChange_fac_app_abs
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:43.248603+00:00
-- url     : https://prove2.me/theorems/61717396-0115-5562-aa20-9975a24404f9
-- title:
--   Abstract derived base change map for exact left adjoints, read through the units
-- statement:
--   For adjunctions $I\dashv I'$, $J\dashv J'$ with exact left adjoints, additive $F$, $G$ and an exchange $\varepsilon$, $J^+$ of the derived unit of $F$ followed by the derived base change map equals the image of the mate of the termwise exchange followed by the derived unit of $G$ and $G$ of $I^+$ commuting with $K^+$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {F : A ⥤ B} {J : B ⥤ D} {I : A ⥤ C} {G : C ⥤ D} {RI : C ⥤ A} {RJ : D ⥤ B}
  [F.Additive] [J.Additive] [I.Additive] [G.Additive] [RI.Additive] [RJ.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [I.PreservesInjectiveObjects] [RI.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]
  [F.PreservesInjectiveObjects]
  (adjI : I ⊣ RI) (adjJ : J ⊣ RJ) (ε : RI ⋙ F ≅ G ⋙ RJ) (a : F ⋙ J ≅ I ⋙ G)
omit [EnoughInjectives B] [I.PreservesInjectiveObjects] [F.PreservesInjectiveObjects]

theorem WeilConjectures.Etale.exactBaseChange_fac_app_abs (K : HomotopyCategory.Plus A) :
    (pullPlus J).map (F.rightDerivedFunctorPlusUnit.app K) ≫
        ((mateEquiv (exactLeftDerivedRightAdjunction adjI)
          (exactLeftDerivedRightAdjunction adjJ)).symm (rightDerivedExchange ε).hom).app
          (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors J).hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
          (((mateEquiv (mapHomotopyCategoryPlusAdjunction adjI)
              (mapHomotopyCategoryPlusAdjunction adjJ)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K) ≫
          G.rightDerivedFunctorPlusUnit.app (I.mapHomotopyCategoryPlus.obj K) ≫
            G.rightDerivedFunctorPlus.map ((pullFactors I).inv.app K) := by sorry
