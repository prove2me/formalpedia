-- Prove2me | Theorems.hex_82.hex_24.Thm_Kyprianou_Ch05_exercise55CreepingZeroFiniteActivityV1
-- name    : Kyprianou.Ch05.exercise55CreepingZeroFiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:13:46.244063+00:00
-- url     : https://prove2.me/theorems/8224a5b5-2fbb-56c9-be09-0b85be729435
-- title:
--   Discounted zero creeping for finite activity and zero drift
-- statement:
--   For zero drift and finite jump intensity, a subordinator has locally right-flat paths almost surely; its strict passage cannot land exactly at a positive level.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), creeping case reduction

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exercise55CreepingZeroFiniteActivityV1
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
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFinite : Pi (Set.Ioi (0 : ℝ)) ≠ ⊤)
    (hd : d = 0) :
    ∀ alpha x : ℝ, 0 ≤ alpha → 0 < x →
      exponentialCreepingMoment P Y death alpha x = 0 := by sorry
