-- Prove2me | Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
-- name    : adaptedGenuineLeftLimitStronglyPredictableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:54:29.773173+00:00
-- url     : https://prove2.me/theorems/b6e9e8b9-b00d-5bcd-92b6-95818e468b78
-- title:
--   The genuine left-limit version of an adapted real process is predictable
-- statement:
--   For an adapted real process on nonnegative time, a process agreeing everywhere at positive times with its genuine left limits and measurable initially is predictable.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_03.hex_00.Thm_genuineLeftLimitVersionIsLeftContinuousAtPositiveTimeV1
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem adaptedGenuineLeftLimitStronglyPredictableV1
    {Ω : Type} [MeasurableSpace Ω] (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X L : NNReal → Ω → ℝ) (hX : StronglyAdapted F X)
    (hzero : StronglyMeasurable[F 0] (L 0))
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) :
    IsStronglyPredictable F L := by sorry
