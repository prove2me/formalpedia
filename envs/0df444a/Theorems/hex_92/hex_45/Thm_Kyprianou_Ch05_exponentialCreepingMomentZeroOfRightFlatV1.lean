-- Prove2me | Theorems.hex_92.hex_45.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfRightFlatV1
-- name    : Kyprianou.Ch05.exponentialCreepingMomentZeroOfRightFlatV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:48:48.501803+00:00
-- url     : https://prove2.me/theorems/9245454e-19a1-4752-b878-0be35564c84a
-- title:
--   Right locally flat monotone paths cannot creep
-- statement:
--   At a finite strict upcrossing, a right-flat path with zero overshoot has a later time at the same level. By monotonicity all strictly exceeding times lie after that later time. This contradicts the infimum defining the strict clock. Thus the discounted creeping integrand vanishes almost surely.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exponentialCreepingMomentZeroOfRightFlatV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (hflat : ∀ᵐ w ∂P, ∀ t : NNReal, ∃ u : NNReal, t < u ∧ Y u w = Y t w)
    (alpha x : ℝ) :
    exponentialCreepingMoment P Y death alpha x = 0 := by sorry
