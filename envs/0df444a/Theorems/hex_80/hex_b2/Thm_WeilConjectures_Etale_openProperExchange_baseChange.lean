-- Prove2me | Theorems.hex_80.hex_b2.Thm_WeilConjectures_Etale_openProperExchange_baseChange
-- name    : WeilConjectures.Etale.openProperExchange_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:03.448168+00:00
-- url     : https://prove2.me/theorems/80b2895c-2c91-587e-97d1-4a5ea6391523
-- title:
--   The open–proper exchange commutes with base change
-- statement:
--   For cartesian squares $H:(j_P,r,g,j_V)$ and its base change $H'$, with the base change squares of $j$, $j_P$, $j_V$, the base change map is compatible with the exchange $j_{V!}Rr_*\cong Rg_*j_{P!}$ (`openProperExchange`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4, end of the proof, p. 224; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216, and (5.1.3.2), p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_00.Def_WeilConjectures_Etale_OpenProperExchangeBaseChangeDefs

attribute [local instance] WeilConjectures.Etale.o3bc5fShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)
open WeilConjectures.Etale.OpenProperExchange (openProperExchange)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {U P X V Y U' P' X' V' Y' : Scheme.{0}}
  {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X} [IsOpenImmersion jP] {r : P ⟶ V} {g : X ⟶ Y}
  {jV : V ⟶ Y} [IsOpenImmersion jV]
  {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP'] {r' : P' ⟶ V'}
  {g' : X' ⟶ Y'} {jV' : V' ⟶ Y'} [IsOpenImmersion jV']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X} {vV : V' ⟶ V} {v : Y' ⟶ Y}

theorem WeilConjectures.Etale.openProperExchange_baseChange (H : IsPullback jP r g jV) (H' : IsPullback jP' r' g' jV')
    (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX) (hV : IsPullback vV jV' jV v)
    (wG : vX ≫ g = g' ≫ v) (wR : vP ≫ r = r' ≫ vV)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pullPlus (smallEtalePullback v)).map ((openProperExchange jP r g jV H j (𝟭 _)).app K) ≫
        (derivedBaseChange wG).app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush g').map ((shriekBaseChangePlus (hj.paste_vert hP)).hom.app K) =
      (shriekBaseChangePlus hV).hom.app ((lerayShriekAb j r).obj K) ≫
        (pullPlus (shriek jV')).map ((derivedBaseChange wR).app ((pullPlus (shriek j)).obj K) ≫
          (derivedPush r').map ((shriekBaseChangePlus hj).hom.app K)) ≫
        (openProperExchange jP' r' g' jV' H' j' (𝟭 _)).app
          ((pullPlus (smallEtalePullback vU)).obj K) := by sorry
