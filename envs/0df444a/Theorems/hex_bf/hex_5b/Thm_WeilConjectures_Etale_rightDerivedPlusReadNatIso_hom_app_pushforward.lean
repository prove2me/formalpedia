-- Prove2me | Theorems.hex_bf.hex_5b.Thm_WeilConjectures_Etale_rightDerivedPlusReadNatIso_hom_app_pushforward
-- name    : WeilConjectures.Etale.rightDerivedPlusReadNatIso_hom_app_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:50.043525+00:00
-- url     : https://prove2.me/theorems/bf5b5c7e-cedc-5543-a262-02404b6c52d7
-- title:
--   Reading $H^nRp_*$ as $R^np_*$ through the chosen injective resolution
-- statement:
--   For $p:W\to Z$, a sheaf $G$ and $n$, the identification $H^n(Rp_*(G[0]))\cong R^np_*G$ (`rightDerivedPlusReadNatIso`) is the reading through the chosen injective resolution of $G$ followed by the identification of $R^np_*G$ with $H^n(p_*I)$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (derivedPushReadbackIso rightDerivedPlusReadNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

theorem WeilConjectures.Etale.rightDerivedPlusReadNatIso_hom_app_pushforward {W Z : Scheme.{0}} (p : W ⟶ Z)
    (G : SmallEtaleAbelianSheaf W) (n : ℕ) :
    (rightDerivedPlusReadNatIso (smallEtalePushforward p) n).hom.app G =
      (derivedPushReadbackIso (smallEtalePushforward p) (injectiveResolution G) n ≪≫
        ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward p) n).symm).hom := by sorry
