-- Prove2me | Theorems.hex_67.hex_02.Thm_WeilConjectures_Etale_baseChange_topRead_core_D
-- name    : WeilConjectures.Etale.baseChange_topRead_core_D
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:47.524484+00:00
-- url     : https://prove2.me/theorems/6702e32b-f2b8-5b4a-bbfb-3b4b548d9227
-- title:
--   Core identity for the base change of the top reading, derived form
-- statement:
--   Variant of `baseChange_topRead_core` stated with maps into single complexes $M[-e]$ in $D^+$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4 and its proof, pp. 222–224, Lemma 5.2.3, p. 222, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

theorem WeilConjectures.Etale.baseChange_topRead_core_D (wP : vP ≫ p = p' ≫ v) (e : ℤ)
    {Y : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)}
    {Y' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P')} {M0 M : SmallEtaleAbelianSheaf P}
    {M0' M' : SmallEtaleAbelianSheaf P'}
    (κ : Y ⟶ (DerivedCategory.Plus.singleFunctor _ e).obj M0) (c : M0 ⟶ M)
    (t : (smallEtalePullback vP).obj M0 ⟶ M0')
    (κ' : Y' ⟶ (DerivedCategory.Plus.singleFunctor _ e).obj M0') (c' : M0' ⟶ M')
    (g : (smallEtalePullback vP).obj M ⟶ M')
    (h : (pullPlus (smallEtalePullback v)).obj ((derivedPush p).obj Y) ⟶ (derivedPush p').obj Y')
    (hi : (pullPlus (smallEtalePullback v)).map ((derivedPush p).map κ) ≫
        (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj M0) ≫
        (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app M0 ≫
          (DerivedCategory.Plus.singleFunctor _ e).map t) = h ≫ (derivedPush p').map κ')
    (hc : (smallEtalePullback vP).map c ≫ g = t ≫ c') :
    (pullPlus (smallEtalePullback v)).map ((derivedPush p).map
        (κ ≫ (DerivedCategory.Plus.singleFunctor _ e).map c)) ≫
      (derivedBaseChange wP).app ((DerivedCategory.Plus.singleFunctor _ e).obj M) ≫
      (derivedPush p').map ((exactPlusSingleNatIso (smallEtalePullback vP) e).hom.app M ≫
        (DerivedCategory.Plus.singleFunctor _ e).map g) =
    h ≫ (derivedPush p').map (κ' ≫ (DerivedCategory.Plus.singleFunctor _ e).map c') := by sorry
