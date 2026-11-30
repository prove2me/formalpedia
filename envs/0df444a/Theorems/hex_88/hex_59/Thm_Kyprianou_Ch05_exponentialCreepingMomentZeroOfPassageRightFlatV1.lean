-- Prove2me | Theorems.hex_88.hex_59.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfPassageRightFlatV1
-- name    : Kyprianou.Ch05.exponentialCreepingMomentZeroOfPassageRightFlatV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:41:43.616522+00:00
-- url     : https://prove2.me/theorems/88598616-113c-4056-863d-fcd574d4e01c
-- title:
--   exponentialCreepingMomentZeroOfPassageRightFlatV1
-- statement:
--   It suffices that the path is right-flat at the finite passage time. If the landing equals the level, monotonicity and the flat interval contradict the definition of the infimum of strict crossing times.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), finite activity

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exponentialCreepingMomentZeroOfPassageRightFlatV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (alpha x : ℝ)
    (hflat : ∀ᵐ w ∂P, PassageFinite Y death x w →
      ∃ u : NNReal, passageFiniteTime Y death x w < u ∧
        Y u w = Y (passageFiniteTime Y death x w) w) :
    exponentialCreepingMoment P Y death alpha x = 0 := by sorry
