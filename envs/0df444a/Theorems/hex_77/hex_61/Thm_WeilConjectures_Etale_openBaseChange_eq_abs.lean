-- Prove2me | Theorems.hex_77.hex_61.Thm_WeilConjectures_Etale_openBaseChange_eq_abs
-- name    : WeilConjectures.Etale.openBaseChange_eq_abs
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:48.347492+00:00
-- url     : https://prove2.me/theorems/7761be90-7940-552a-b3cf-7998e4059b4d
-- title:
--   Abstract form of the derived open base change isomorphism
-- statement:
--   For adjunctions $I\dashv I'$, $J\dashv J'$ with exact left adjoints, additive $F$, $G$, an exchange $\varepsilon$ and $a$ equal to the mate of $\varepsilon$, the isomorphism $J^+\circ RF\cong RG\circ I^+$ obtained by composing $R(JF)\cong J^+RF$, $R(a)$, $R(GI)\cong RG\circ RI$ and $RI\cong I^+$ is the mate of the derived exchange.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso rightDerivedPostExactNatIso)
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

theorem WeilConjectures.Etale.openBaseChange_eq_abs (ha : (mateEquiv adjI adjJ).symm ε.hom = a.hom) :
    ((rightDerivedPostExactNatIso F J).symm ≪≫ rightDerivedOfNatIso a ≪≫
        rightDerivedCompositionNatIso I G ≪≫
        Functor.isoWhiskerRight (rightDerivedExactNatIso I) G.rightDerivedFunctorPlus).hom =
      (mateEquiv (exactLeftDerivedRightAdjunction adjI)
        (exactLeftDerivedRightAdjunction adjJ)).symm (rightDerivedExchange ε).hom := by sorry
