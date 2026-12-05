-- Prove2me | Theorems.hex_73.hex_ec.Thm_WeilConjectures_Homological_ShiftStep_singleRead_pullPlus
-- name    : WeilConjectures.Homological.ShiftStep.singleRead_pullPlus
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:56:48.050126+00:00
-- url     : https://prove2.me/theorems/73ecf5d4-90fe-5e8e-a117-0ff664ac3b86
-- title:
--   Reading of the step of $RF\circ G^+$ for an exact $G$
-- statement:
--   Let $G:\mathcal A\to\mathcal A'$ be exact and $F:\mathcal A'\to\mathcal B$ additive. For $N\in\mathcal A$ and $n,m$, the reading of the composite step of $G^+$ and $RF$ in degrees $(n,m)$ at $N$ equals the transport of $G^+(N[-n])\cong(GN)[-n]$, the reading `rightDerivedSingleHomologyNatIso` of $RF$ at $GN$ and $H^mRF$ of the inverse transport in degree $0$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso rightDerivedSingleHomologyNatIso)
variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [EnoughInjectives A']

theorem WeilConjectures.Homological.ShiftStep.singleRead_pullPlus (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (F : A' ⥤ B) [F.Additive] (N : A) (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G (n : ℤ)).hom.app N)) ≫
      (rightDerivedSingleHomologyNatIso F n m).hom.app (G.obj N) =
    (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus G)) (rfShift F)) n m).hom.app N ≫
      (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (F.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso G 0).hom.app N)) := by sorry
