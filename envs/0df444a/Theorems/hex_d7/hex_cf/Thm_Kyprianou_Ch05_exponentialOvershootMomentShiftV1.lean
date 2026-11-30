-- Prove2me | Theorems.hex_d7.hex_cf.Thm_Kyprianou_Ch05_exponentialOvershootMomentShiftV1
-- name    : Kyprianou.Ch05.exponentialOvershootMomentShiftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:52:36.138039+00:00
-- url     : https://prove2.me/theorems/d7cfad54-0f4b-42f2-8f49-24eed4f30f75
-- title:
--   Exponential overshoot moment equals the shifted passage moment
-- statement:
--   Shift the spatial exponential from the landing value to the overshoot under the same finite passage indicator. The two integrands agree pointwise, so Bochner integration gives the identity.
-- source:
--   Kyprianou (2006), Exercise 5.5(iii), supporting identity

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exponentialOvershootMomentShiftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal)
    (alpha beta x : ℝ) :
    exponentialOvershootMoment P Y death alpha beta x =
      Real.exp (beta*x) * exponentialFirstPassageMoment P Y death alpha beta x := by sorry
