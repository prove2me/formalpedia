-- Prove2me | Theorems.hex_9b.hex_a3.Thm_WeilConjectures_Homological_pullPlusShriekComp_commShift
-- name    : WeilConjectures.Homological.pullPlusShriekComp_commShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:24:58.288078+00:00
-- url     : https://prove2.me/theorems/9ba3f3e4-22d0-5681-9e4d-28715bf902c9
-- title:
--   The composition isomorphism of extensions by zero commutes with shifts
-- statement:
--   For open immersions $j:U\to P$, $k:P\to X$, the isomorphism $(kj)^+_!\cong k^+_!\circ j^+_!$ on $D^+$ (`pullPlusShriekComp`) commutes with the shift.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2–5.1.8, pp. 214–219; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

theorem WeilConjectures.Homological.pullPlusShriekComp_commShift {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ X) [IsOpenImmersion k] :
    NatTrans.CommShift (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom ℤ := by sorry
