-- Prove2me | Theorems.hex_c9.hex_57.Thm_Kyprianou_Ch05_exercise57IndexZeroLimitV1
-- name    : Kyprianou.Ch05.exercise57IndexZeroLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:31:37.185354+00:00
-- url     : https://prove2.me/theorems/c957dc55-320d-49db-84ee-e77761c452f1
-- title:
--   Exercise 5.7(iii): index-zero limits
-- statement:
--   Exercise 5.7(iii): index-zero limits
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

theorem Kyprianou.Ch05.exercise57IndexZeroLimitV1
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
(∀ atZero : Bool,
      (if atZero then RegularlyVaryingAtZero Phi 0
       else RegularlyVaryingAtInfinity Phi 0) →
      (∀ epsilon : Real, 0 < epsilon →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              Yleft (passageFiniteTime Y death x omega) omega / x >
                epsilon}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0)) ∧
      (∀ M : Real, 0 < M →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              passageOvershoot Y death x omega / x ≤ M}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0))) := by sorry
