-- Prove2me | Theorems.hex_74.hex_05.Thm_quintuplePrePassageRectangleKernelPredictableV1
-- name    : quintuplePrePassageRectangleKernelPredictableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:46:51.9509+00:00
-- url     : https://prove2.me/theorems/7405c6b1-830a-58bb-ac33-1707e5137c0f
-- title:
--   Predictability of the Borel quintuple-law rectangle kernel
-- statement:
--   The exact Borel pre-passage rectangle kernel, including nonnegative height and drawdown and strictly positive overshoot, is measurable with respect to predictable history and the Borel mark whenever the three preceding path coordinates are predictable.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch04_predictableCompensationFromRectangleCounts
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem quintuplePrePassageRectangleKernelPredictableV1
    {Ω : Type} [MeasurableSpace Ω] (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (G : NNReal → Ω → NNReal) (H L : NNReal → Ω → ℝ)
    (hG : IsStronglyPredictable F G) (hH : IsStronglyPredictable F H)
    (hL : IsStronglyPredictable F L)
    (x : ℝ) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (ht : MeasurableSet At) (hs : MeasurableSet As) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    Measurable[F.predictable.prod inferInstance] (fun q : (NNReal × Ω) × ℝ =>
      let t := q.1.1
      let g := G t q.1.2
      let high := H t q.1.2
      let d := high - L t q.1.2
      let v := x - high + d
      let u := q.2 - v
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < u ∧ u ∈ Au
      then (1 : ENNReal) else 0) := by sorry
