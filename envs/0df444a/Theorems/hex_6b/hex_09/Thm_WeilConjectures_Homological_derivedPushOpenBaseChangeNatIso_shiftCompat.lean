-- Prove2me | Theorems.hex_6b.hex_09.Thm_WeilConjectures_Homological_derivedPushOpenBaseChangeNatIso_shiftCompat
-- name    : WeilConjectures.Homological.derivedPushOpenBaseChangeNatIso_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:34:05.122852+00:00
-- url     : https://prove2.me/theorems/6b09c256-adba-5c51-b959-90eedf628cf4
-- title:
--   Open base change for derived pushforward is compatible with the shift step
-- statement:
--   For a cartesian square with open immersions $j_P$, $j_V$ and $r$, $g$, the base change isomorphism $j_V^{*+}\circ Rg_*\cong Rr_*\circ j_P^{*+}$ (`derivedPushOpenBaseChangeNatIso`) is compatible with the shift steps.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2–5.1.8, pp. 214–219; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Homological.derivedPushOpenBaseChangeNatIso_shiftCompat {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) :
    ShiftStep.Compat
      (ShiftStep.comp (rfShift (smallEtalePushforward g)) (ShiftStep.ofCommShift (pullPlus (restr jV))))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (restr jP))) (rfShift (smallEtalePushforward r)))
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom := by sorry
