-- Prove2me | Theorems.hex_bd.hex_3b.Thm_WeilConjectures_Homological_lerayOpenRestrict_shiftCompat
-- name    : WeilConjectures.Homological.lerayOpenRestrict_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:00:08.746413+00:00
-- url     : https://prove2.me/theorems/bd3bc3ea-9414-55e0-9c3f-938d98479f11
-- title:
--   The open-proper restriction isomorphism is compatible with the shift step
-- statement:
--   The restriction isomorphism of SGA 4 XVII 5.1.5 between $j_V^{*+}Rg_*(j_Pj)^+_!$ and $Rr_*j^+_!$ (`lerayOpenRestrict`) is compatible with the shift steps.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5 (5.1.5.2), p. 215; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)


open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

theorem WeilConjectures.Homological.lerayOpenRestrict_shiftCompat {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] :
    ShiftStep.Compat
      (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP))))
        (rfShift (smallEtalePushforward g))) (ShiftStep.ofCommShift (pullPlus (restr jV))))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r)))
      (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict jP r g jV H j).hom := by sorry
