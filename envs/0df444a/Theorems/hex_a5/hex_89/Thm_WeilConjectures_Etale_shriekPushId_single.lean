-- Prove2me | Theorems.hex_a5.hex_89.Thm_WeilConjectures_Etale_shriekPushId_single
-- name    : WeilConjectures.Etale.shriekPushId_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:41.951155+00:00
-- url     : https://prove2.me/theorems/a58984b9-7efc-5100-926d-dd83f11d82c2
-- title:
--   The identification $R(1)_*1_!\cong\mathrm{id}$ on single complexes
-- statement:
--   For a scheme $X$, $n\in\mathbb Z$ and an abelian étale sheaf $G$ on $X$: on $G[-n]$, the identification $R(1_X)_*\circ(1_X)_!^+\cong\mathrm{id}$ (assembled from `shriekIdPlus`, the left unitor and `pushIdPlus`) equals $R(1_X)_*$ of $\varepsilon$ for $(1_X)_!$, the identification $R(1_X)_*\cong(1_X)_*$ of the exact functor $(1_X)_*$ on single complexes, and the single complex of $(1_X)_*(1_X)_!G\cong(1_X)_!G\cong G$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (the derived functor of an exact functor is computed termwise). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_69.Def_WeilConjectures_Etale_ShriekPushIdSingleDefs

attribute [local instance] WeilConjectures.Etale.c13diShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso exactPlusSingleNatIso)
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekPushId_single (X : Scheme.{0}) (n : ℤ) (G : SmallEtaleAbelianSheaf X) :
    (Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
        pushIdPlus X).hom.app ((Sp _ n).obj G) =
      (derivedPush (𝟙 X)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) n).hom.app G) ≫
        (rightDerivedExactNatIso (smallEtalePushforward (𝟙 X))).hom.app ((Sp _ n).obj ((shriek (𝟙 X)).obj G)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward (𝟙 X)) n).hom.app ((shriek (𝟙 X)).obj G) ≫
        (Sp _ n).map ((smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj G) ≫ (shriekIdIso X).hom.app G) := by sorry
