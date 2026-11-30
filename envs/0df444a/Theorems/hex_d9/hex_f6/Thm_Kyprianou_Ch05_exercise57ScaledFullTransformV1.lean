-- Prove2me | Theorems.hex_d9.hex_f6.Thm_Kyprianou_Ch05_exercise57ScaledFullTransformV1
-- name    : Kyprianou.Ch05.exercise57ScaledFullTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:31:32.984329+00:00
-- url     : https://prove2.me/theorems/d9f614af-9570-4155-87aa-a44ad1a1668b
-- title:
--   Exercise 5.7(ii): integrated scaled full transform
-- statement:
--   Exercise 5.7(ii): integrated scaled full transform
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

theorem Kyprianou.Ch05.exercise57ScaledFullTransformV1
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
    (hLeft : IsLeftLimitVersion P Y Yleft) :
(∀ beta gamma q t : Real,
      0 ≤ beta → 0 ≤ gamma → gamma < q → 0 < t →
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q*x) *
          jointFirstPassageMoment P Y Yleft death (beta/t) (gamma/t) (t*x)
          false ∂volume) =
        (Phi (q/t) - Phi (gamma/t)) /
          ((q-gamma) * Phi ((q+beta)/t))) := by sorry
