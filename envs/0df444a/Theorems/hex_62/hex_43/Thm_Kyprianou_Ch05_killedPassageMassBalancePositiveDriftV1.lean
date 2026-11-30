-- Prove2me | Theorems.hex_62.hex_43.Thm_Kyprianou_Ch05_killedPassageMassBalancePositiveDriftV1
-- name    : Kyprianou.Ch05.killedPassageMassBalancePositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:23:38.608055+00:00
-- url     : https://prove2.me/theorems/624356ca-b7a8-5b2d-8692-d9817b4eef67
-- title:
--   killedPassageMassBalancePositiveDriftV1
-- statement:
--   Use the general positive-killing tail identity. At zero killing, positive drift gives a positive unit Laplace exponent and hence almost-sure finite passage.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPassageMassBalancePositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} + ENNReal.ofReal eta * U 0 (Iic x) = 1 := by sorry
