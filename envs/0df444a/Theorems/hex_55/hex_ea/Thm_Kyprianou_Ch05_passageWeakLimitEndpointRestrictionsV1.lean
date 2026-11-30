-- Prove2me | Theorems.hex_55.hex_ea.Thm_Kyprianou_Ch05_passageWeakLimitEndpointRestrictionsV1
-- name    : Kyprianou.Ch05.passageWeakLimitEndpointRestrictionsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:21:49.899272+00:00
-- url     : https://prove2.me/theorems/55ea5f97-1956-4108-b065-124c2b587124
-- title:
--   Endpoint restrictions for weak passage probability limits
-- statement:
--   Index zero excludes a probability weak limit and index one forces the Dirac mass at (1,0).
-- source:
--   Kyprianou (2006), Exercise 5.7

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
open scoped Topology Classical

theorem Kyprianou.Ch05.passageWeakLimitEndpointRestrictionsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)     (atZero : Bool) (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P)
        (if atZero then atTop else nhdsWithin (0 : Real) (Ioi 0))
        (nhds (∫ z, f z ∂mu))) :
    (¬ (if atZero then RegularlyVaryingAtZero Phi 0 else RegularlyVaryingAtInfinity Phi 0)) ∧
    ((if atZero then RegularlyVaryingAtZero Phi 1 else RegularlyVaryingAtInfinity Phi 1) →
      mu = Measure.dirac (1,0)) := by sorry
