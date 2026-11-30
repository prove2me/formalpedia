-- Prove2me | Theorems.hex_5e.hex_c4.Thm_Kyprianou_Ch05_passageWeakLimitImpliesIntegratedMomentLimitV1
-- name    : Kyprianou.Ch05.passageWeakLimitImpliesIntegratedMomentLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:17:00.237021+00:00
-- url     : https://prove2.me/theorems/5ec4df73-3804-4b2a-985b-e648f79d6c66
-- title:
--   Weak passage convergence implies integrated moment convergence
-- statement:
--   Dominated convergence transfers bounded continuous passage convergence to the exponentially weighted spatial passage transform.
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.passageWeakLimitImpliesIntegratedMomentLimitV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (l : Filter Real) [l.IsCountablyGenerated]
    (hp : ∀ᶠ t in l, 0 < t)
    (hscale : ∀ y : Real, 0 < y → Tendsto (fun t => t*y) l l)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu)))
    (a : Real) (ha : 0 ≤ a) :
    Tendsto (fun t => ∫ y in Ioi (0 : Real), Real.exp (-y) *
      jointFirstPassageMoment P Y Yleft death (a/t) 0 (t*y) false) l
      (nhds (∫ y in Ioi (0 : Real), Real.exp (-y) *
        (∫ z : Real × Real, Real.exp (-a*y*min 1 (max 0 z.1)) ∂mu))) := by sorry
