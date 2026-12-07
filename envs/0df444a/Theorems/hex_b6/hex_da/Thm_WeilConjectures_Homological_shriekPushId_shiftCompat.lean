-- Prove2me | Theorems.hex_b6.hex_da.Thm_WeilConjectures_Homological_shriekPushId_shiftCompat
-- name    : WeilConjectures.Homological.shriekPushId_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:04:56.886838+00:00
-- url     : https://prove2.me/theorems/b6da536c-843a-5dea-baec-33107df4945e
-- title:
--   The identification $R(1_X,1_X)_!\cong\mathrm{id}$ is compatible with the shift step
-- statement:
--   For a scheme $X$, the isomorphism $R(1_X,1_X)_!\cong\mathrm{id}$ (`shriekPushId`) is compatible with the shift steps (the step of $R(1)_*\circ1^+_!$ and the identity step).
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)


open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

theorem WeilConjectures.Homological.shriekPushId_shiftCompat (X : Scheme.{0}) :
    ShiftStep.Compat
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (𝟙 X)))) (rfShift (smallEtalePushforward (𝟙 X))))
      (ShiftStep.id _) (WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom := by sorry
