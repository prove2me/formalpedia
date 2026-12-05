-- Prove2me | Theorems.hex_89.hex_40.Thm_Kyprianou_Ch08_StageB_upperExitPositiveHRatioV1
-- name    : Kyprianou.Ch08.StageB.upperExitPositiveHRatioV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:30.461956+00:00
-- url     : https://prove2.me/theorems/89409786-0eac-5aff-ab24-f73aecf05dc0
-- title:
--   Positive-discount first passage is the H ratio
-- statement:
--   When the discounted H process is a right-continuous martingale, a finite strict upper exit contacts the barrier, and H is nonnegative and bounded by its barrier value before exit, the positive-discount exit transform equals the initial H value divided by the barrier H value.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.upperExitPositiveHRatioV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ) (hq : 0 < q) (hHa : H a ≠ 0)
    (hH : ∀ z ≤ a, 0 ≤ H z ∧ H z ≤ H a)
    (hτ : MeasureTheory.IsStoppingTime F τ)
    (hMart : Martingale (fun (t : ℝ≥0) w => Real.exp (-q*(t : ℝ))*H (Y t w)) F P)
    (hRight : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q*(s : ℝ))*H (Y s w)) (Ici t) t)
    (hInit : ∀ᵐ w ∂P, Y 0 w = y)
    (hPath : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → Y t w ≤ a) ∧
      (∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → Y t w = a)) :
    (∫ w, discountedAt q (τ w) ∂P) = H y / H a := by sorry
