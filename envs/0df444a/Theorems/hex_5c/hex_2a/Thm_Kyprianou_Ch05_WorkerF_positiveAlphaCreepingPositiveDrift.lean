-- Prove2me | Theorems.hex_5c.hex_2a.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCreepingPositiveDrift
-- name    : Kyprianou.Ch05.WorkerF.positiveAlphaCreepingPositiveDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:24:54.990028+00:00
-- url     : https://prove2.me/theorems/5c2a576f-9f2a-4987-995e-eadbaafef4af
-- title:
--   positiveAlphaCreepingPositiveDrift
-- statement:
--   For positive drift use strict monotonicity, general marked regeneration and occupation windows. The near-zero limit follows from Lemma 5.11 in infinite activity and the finite-jump mass-balance squeeze otherwise. Apply the accepted abstract tail-ratio squeeze and killed crossing normalisation.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
open Set
open scoped Topology

theorem Kyprianou.Ch05.WorkerF.positiveAlphaCreepingPositiveDrift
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
  (0 < d → 0 < alpha →
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta)))
 := by
  sorry
