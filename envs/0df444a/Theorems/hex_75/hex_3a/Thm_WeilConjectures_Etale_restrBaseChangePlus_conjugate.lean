-- Prove2me | Theorems.hex_75.hex_3a.Thm_WeilConjectures_Etale_restrBaseChangePlus_conjugate
-- name    : WeilConjectures.Etale.restrBaseChangePlus_conjugate
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:09.123331+00:00
-- url     : https://prove2.me/theorems/753a7501-c34b-51c0-abab-2e9e078c3786
-- title:
--   The open restriction base change is conjugate to the exchange of derived pushforwards
-- statement:
--   For a cartesian square $(u,j',j,i)$ with $j$, $j'$ open immersions, the conjugate of the restriction base change $j'^*i^*\cong u^*j^*$, for the composite adjunctions, is the exchange $Ri_*Rj'_*\cong Rj_*Ru_*$ of derived pushforwards (`derivedPushExchange`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

theorem WeilConjectures.Etale.restrBaseChangePlus_conjugate {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i) :
    conjugateEquiv ((derivedPullPushAdjunction i).comp (restrDerivedAdj j'))
        ((restrDerivedAdj j).comp (derivedPullPushAdjunction u)) (restrBaseChangePlus h).hom =
      (derivedPushExchange h.flip.w).hom := by sorry
