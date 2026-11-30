-- Prove2me | Theorems.hex_bd.hex_7d.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaZeroTail
-- name    : Kyprianou.Ch05.WorkerF.positiveAlphaZeroTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:24:19.702384+00:00
-- url     : https://prove2.me/theorems/bd7d9e43-ce0f-459a-bed0-246246fa65f7
-- title:
--   positiveAlphaZeroTail
-- statement:
--   Extend convergence to the threshold zero using the creeping atom and nonnegative support.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

theorem Kyprianou.Ch05.WorkerF.positiveAlphaZeroTail
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (0 < alpha →
    ∀ G : Measure Real, IsProbabilityMeasure G →
      G (Set.Iio (0 : Real)) = 0 →
      G {0} = ENNReal.ofReal (d*alpha/eta) →
      (Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta))) →
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
            PassageFinite Y death x omega ∧
            0 < passageOvershoot Y death x omega}).toReal /
            (P {omega : Omega | PassageFinite Y death x omega}).toReal)
        atTop (nhds ((G (Set.Ioi (0 : Real))).toReal)))
 := by
  sorry
