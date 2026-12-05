-- Prove2me | Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
-- name    : WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_hom_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:56.594729+00:00
-- url     : https://prove2.me/theorems/934aecdc-8e66-512e-81b3-c68cd366559d
-- title:
--   The derived open base change isomorphism is the derived base change map
-- statement:
--   For a cartesian square $(j_P,r,g,j_V)$ with $j_P$, $j_V$ open immersions, the isomorphism $j_V^*Rg_*\cong Rr_*j_P^*$ (`derivedPushOpenBaseChangeNatIso`) is the derived base change map of the square (`restrBaseChange`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214, and (5.1.3.2), p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological


open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
  (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)

theorem WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_hom_eq :
    (derivedPushOpenBaseChangeNatIso jP r g jV H).hom = restrBaseChange H.w := by sorry
