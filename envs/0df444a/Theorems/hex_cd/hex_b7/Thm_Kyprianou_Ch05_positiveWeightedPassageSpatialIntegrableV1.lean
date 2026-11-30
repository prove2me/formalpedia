-- Prove2me | Theorems.hex_cd.hex_b7.Thm_Kyprianou_Ch05_positiveWeightedPassageSpatialIntegrableV1
-- name    : Kyprianou.Ch05.positiveWeightedPassageSpatialIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:10:52.274038+00:00
-- url     : https://prove2.me/theorems/cdb7a716-f185-5cc6-b001-c2d2515b6c7b
-- title:
--   Exponentially weighted jump moments are integrable over positive barriers
-- statement:
--   Exponentially weighted jump moments are integrable over positive barriers
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveWeightedPassageSpatialIntegrableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q beta gamma : Real) (hq : 0 < q) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) :
    IntegrableOn (fun x => Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x true) (Ioi 0) := by sorry
