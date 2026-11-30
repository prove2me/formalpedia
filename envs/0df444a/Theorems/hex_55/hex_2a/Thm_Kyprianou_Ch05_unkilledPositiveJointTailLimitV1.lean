-- Prove2me | Theorems.hex_55.hex_2a.Thm_Kyprianou_Ch05_unkilledPositiveJointTailLimitV1
-- name    : Kyprianou.Ch05.unkilledPositiveJointTailLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:27:22.516342+00:00
-- url     : https://prove2.me/theorems/552ad94f-ef65-42e6-97f1-52596601d7dd
-- title:
--   Positive joint-tail convergence for the finite-mean unkilled subordinator
-- statement:
--   For a nonlattice finite-mean unkilled subordinator, positive joint-tail probabilities converge to the integrated shifted Levy tail divided by the mean.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPositiveJointTailLimitV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (a b : Real) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun x : Real =>
      ((Measure.map (fun w : Omega => (passageOvershoot Y death x w,
        passageUndershoot Y Yleft death x w)) P) (Ioi a ×ˢ Ioi b)).toReal) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) /
        (∫ w, Y 1 w ∂P))) := by sorry
