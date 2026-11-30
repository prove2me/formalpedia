-- Prove2me | Theorems.hex_a9.hex_bc.Thm_Kyprianou_Ch05_dynkinLampertiWeakLimitFromPotentialTailsV1
-- name    : Kyprianou.Ch05.dynkinLampertiWeakLimitFromPotentialTailsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:40:51.7489+00:00
-- url     : https://prove2.me/theorems/a9bc0609-1e9e-400f-898f-3256481170c8
-- title:
--   Dynkin-Lamperti weak convergence from the potential and Levy tail asymptotics
-- statement:
--   Dynkin-Lamperti weak convergence from the potential and Levy tail asymptotics
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiWeakLimitFromPotentialTailsV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (l : Filter Real) [l.IsCountablyGenerated]
    (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hp : ∀ᶠ x in l, 0 < x)
    (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hCum : ∀ r : Real, 0 < r → Tendsto
      (fun x => ((U 0) (Icc 0 (r*x))).toReal*Phi (1/x)) l
      (nhds (r^alpha/Real.Gamma (1+alpha))))
    (hTail : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/Phi (1/x)) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => scaledPassageTestExpectation P Y Yleft death x f)
        l (nhds (dynkinLampertiTestIntegral alpha f)) := by sorry
