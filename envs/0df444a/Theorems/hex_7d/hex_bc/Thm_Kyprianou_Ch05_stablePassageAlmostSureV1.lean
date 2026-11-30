-- Prove2me | Theorems.hex_7d.hex_bc.Thm_Kyprianou_Ch05_stablePassageAlmostSureV1
-- name    : Kyprianou.Ch05.stablePassageAlmostSureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:10:39.891208+00:00
-- url     : https://prove2.me/theorems/7dbc7411-a11b-4e46-813b-ceeae206707a
-- title:
--   Stable subordinator crosses every positive level almost surely
-- statement:
--   Stable subordinator crosses every positive level almost surely
-- source:
--   Kyprianou (2006), Exercise 5.6(iii), pp. 135–136, 325–326

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageAlmostSureV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
  ∀ x : Real, 0 < x → P {w : Omega | PassageFinite Y death x w} = 1 := by sorry
