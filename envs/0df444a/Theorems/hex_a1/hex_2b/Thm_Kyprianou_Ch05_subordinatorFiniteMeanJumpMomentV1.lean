-- Prove2me | Theorems.hex_a1.hex_2b.Thm_Kyprianou_Ch05_subordinatorFiniteMeanJumpMomentV1
-- name    : Kyprianou.Ch05.subordinatorFiniteMeanJumpMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:14:46.414258+00:00
-- url     : https://prove2.me/theorems/a12bc3c7-f1f8-479b-8d1b-30a66291b8d5
-- title:
--   Finite mean equals drift plus Levy jump first moment
-- statement:
--   Finite mean equals drift plus Levy jump first moment
-- source:
--   Kyprianou (2006), Theorem 5.7 and solution to Exercise 5.1; canonical Poisson first moment.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.subordinatorFiniteMeanJumpMomentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hFiniteMean : Integrable (Y (1 : NNReal)) P) :
    ENNReal.ofReal (∫ w, Y 1 w ∂P) =
      ENNReal.ofReal d + ∫⁻ z in Ioi (0 : Real), ENNReal.ofReal z ∂Pi := by sorry
