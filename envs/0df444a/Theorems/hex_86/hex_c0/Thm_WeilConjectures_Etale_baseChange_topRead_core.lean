-- Prove2me | Theorems.hex_86.hex_c0.Thm_WeilConjectures_Etale_baseChange_topRead_core
-- name    : WeilConjectures.Etale.baseChange_topRead_core
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:51.989059+00:00
-- url     : https://prove2.me/theorems/86c0b5e6-217d-5131-a428-6f95009cbb4c
-- title:
--   Core identity for the base change of the top reading
-- statement:
--   For a square $v_Pp=p'v$, $e,d\in\mathbb N$ and compatible data (complexes $Y$, $Y'$, sheaves $M$, $M'$ with maps), the base change map in degree $e+2d$ composed with the top reading identification `topReadShiftIso` of $p$ equals the corresponding composite for $p'$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4 and its proof, pp. 222–224, Lemma 5.2.3, p. 222, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

theorem WeilConjectures.Etale.baseChange_topRead_core (wP : vP ≫ p = p' ≫ v) (e d : ℕ)
    {Y : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)}
    {Y' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P')} {M : SmallEtaleAbelianSheaf P}
    {M' : SmallEtaleAbelianSheaf P'}
    (f : Y ⟶ (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M)
    (g : (smallEtalePullback vP).obj M ⟶ M')
    (h : (pullPlus (smallEtalePullback v)).obj ((derivedPush p).obj Y) ⟶ (derivedPush p').obj Y')
    (f' : Y' ⟶ (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M')
    (hD : (pullPlus (smallEtalePullback v)).map ((derivedPush p).map f) ≫
        (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ (e : ℤ)).obj M) ≫
        (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) (e : ℤ)).hom.app M ≫
          (DerivedCategory.Plus.singleFunctor _ (e : ℤ)).map g) = h ≫ (derivedPush p').map f') :
    (smallEtalePullback v).map
        ((DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map f) ≫
          (topReadShiftIso (smallEtalePushforward p) e d).hom.app M) ≫
      (exactPlusHomologyNatIso (smallEtalePullback v) (2 * (d : ℤ))).inv.app
        ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj M)) ≫
      (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
        ((derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≫
          (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) 0).hom.app M ≫
            (DerivedCategory.Plus.singleFunctor _ 0).map g)) =
    (exactPlusHomologyNatIso (smallEtalePullback v) ((e : ℤ) + 2 * (d : ℤ))).inv.app
        ((derivedPush p).obj Y) ≫
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map h ≫
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((derivedPush p').map f') ≫
      (topReadShiftIso (smallEtalePushforward p') e d).hom.app M' := by sorry
