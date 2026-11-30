-- Prove2me | Theorems.hex_96.hex_37.Thm_Kyprianou_Ch05_exercise57ConverseV1
-- name    : Kyprianou.Ch05.exercise57ConverseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:31:24.371434+00:00
-- url     : https://prove2.me/theorems/9637d7e0-d50e-4a09-8bd5-f80bdca4a8f9
-- title:
--   Exercise 5.7(iv): necessity and nondegenerate converse
-- statement:
--   Exercise 5.7(iv): necessity and nondegenerate converse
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

theorem Kyprianou.Ch05.exercise57ConverseV1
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
     ∀ mu : Measure (Real × Real), IsProbabilityMeasure mu →
       (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real =>
             ∫ omega in {omega : Omega | PassageFinite Y death x omega},
               f (Yleft (passageFiniteTime Y death x omega) omega / x,
                  passageOvershoot Y death x omega / x) ∂P)
           (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
           (nhds (∫ z : Real × Real, f z ∂mu))) →
       (∃ alpha : Real,
          0 ≤ alpha ∧ alpha ≤ 1 ∧
          (if atZero then RegularlyVaryingAtZero Phi alpha
           else RegularlyVaryingAtInfinity Phi alpha)) ∧
       ((¬∃ z : Real × Real, mu = Measure.dirac z) →
         ∃ alpha : Real,
           0 < alpha ∧ alpha < 1 ∧
           (if atZero then RegularlyVaryingAtZero Phi alpha
            else RegularlyVaryingAtInfinity Phi alpha))) := by sorry
