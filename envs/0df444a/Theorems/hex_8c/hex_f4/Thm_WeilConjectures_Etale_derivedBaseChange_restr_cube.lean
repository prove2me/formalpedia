-- Prove2me | Theorems.hex_8c.hex_f4.Thm_WeilConjectures_Etale_derivedBaseChange_restr_cube
-- name    : WeilConjectures.Etale.derivedBaseChange_restr_cube
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:48.659152+00:00
-- url     : https://prove2.me/theorems/8cf49f99-a636-507e-92d7-b062ccc59d38
-- title:
--   Cube of base change maps for open restrictions and pushforwards
-- statement:
--   For a cube with cartesian bottom and top faces $H$, $H'$ over open immersions, cartesian faces $h_V$, $h_P$ and commutative faces $w_G$, $w_R$, on $D^+$ the composite of the restriction base change on $V$, $j_{V'}^*$ of the derived base change map of $w_G$ and the derived open base change of $H'$ equals the derived open base change of $H$ pulled back, the derived base change map of $w_R$, and $Rr'_*$ of the restriction base change on $P$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5.1), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4, end of the proof, p. 224; J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.11 (compatibility of mates with vertical composition), pp. 10–11; J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.12 (compatibility of mates with horizontal composition), pp. 11–12. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)
open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {P X V Y P' X' V' Y' : Scheme.{0}} {jP : P ⟶ X} [IsOpenImmersion jP] {r : P ⟶ V}
  {g : X ⟶ Y} {jV : V ⟶ Y} [IsOpenImmersion jV] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {r' : P' ⟶ V'} {g' : X' ⟶ Y'} {jV' : V' ⟶ Y'} [IsOpenImmersion jV']
  {vP : P' ⟶ P} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}

theorem WeilConjectures.Etale.derivedBaseChange_restr_cube (H : IsPullback jP r g jV) (H' : IsPullback jP' r' g' jV')
    (hV : IsPullback vV jV' jV v) (hP : IsPullback vP jP' jP vX) (wG : vX ≫ g = g' ≫ v)
    (wR : vP ≫ r = r' ≫ vV) (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (restrBaseChangePlus hV).hom.app ((derivedPush g).obj M) ≫
        (pullPlus (restr jV')).map ((derivedBaseChange wG).app M) ≫
        (derivedPushOpenBaseChangeNatIso jP' r' g' jV' H').hom.app ((derivedPull vX).obj M) =
      (derivedPull vV).map ((derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app M) ≫
        (derivedBaseChange wR).app ((pullPlus (restr jP)).obj M) ≫
        (derivedPush r').map ((restrBaseChangePlus hP).hom.app M) := by sorry
