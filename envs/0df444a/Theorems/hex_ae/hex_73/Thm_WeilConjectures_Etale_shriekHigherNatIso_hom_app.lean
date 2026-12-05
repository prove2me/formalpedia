-- Prove2me | Theorems.hex_ae.hex_73.Thm_WeilConjectures_Etale_shriekHigherNatIso_hom_app
-- name    : WeilConjectures.Etale.shriekHigherNatIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:00.240564+00:00
-- url     : https://prove2.me/theorems/ae734a8b-d4c4-5dc6-b860-25519b3e51c9
-- title:
--   Components of the identification $R^q(j,p)_!\cong H^qRp_*j_!$
-- statement:
--   For an open immersion $j:U\to P$, $p:P\to Y$, $q\in\mathbb N$ and $F$, the component at $F$ of $R^q(j,p)_!\cong H^q(Rp_*j^+_!(F[0]))$ (`shriekHigherNatIso`) is $H^qRp_*$ of $j^+_!(F[0])\cong(j_!F)[0]$, followed by the reading of $H^qRp_*$ on a sheaf in degree $0$ as $R^qp_*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–219; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_85.Def_WeilConjectures_Etale_HigherShriekBaseChangeAppEqDerivedDefs

attribute [local instance] WeilConjectures.Etale.derivedShriekBaseChange_preservesFiniteLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits DerivedCategory

open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso rightDerivedPlusReadNatIso higherDirectImageRightDerivedNatIso)
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

theorem WeilConjectures.Etale.shriekHigherNatIso_hom_app {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso j p q).hom.app F =
      (DerivedCategory.Plus.homologyFunctor _ q).map
          ((smallEtalePushforward p).rightDerivedFunctorPlus.map
            ((exactPlusSingleNatIso (shriek j) 0).hom.app F)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) q ≪≫
          (higherDirectImageRightDerivedNatIso p q).symm).hom.app ((shriek j).obj F) := by sorry
