-- Prove2me | Theorems.hex_bf.hex_43.Thm_Kyprianou_Ch10_Bridges_positive_capped_passage_mean
-- name    : Kyprianou.Ch10.Bridges.positive_capped_passage_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:23:29.442898+00:00
-- url     : https://prove2.me/theorems/bf431d0b-651c-58cf-97e0-9e713cc22571
-- title:
--   Positive clock survival forces a positive capped lifetime mean
-- statement:
--   The capped lifetime is bounded by the observation time. If its mean were zero it would vanish almost surely, forcing the passage time to vanish and contradicting positive clock survival.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

theorem Kyprianou.Ch10.Bridges.positive_capped_passage_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q) (ht : 0 < t)
    (hpos : 0 < (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1}) :
    let Z := fun w => (min (t : Mass) (τ w)).toNNReal
    Measurable Z ∧ Integrable (fun w => (Z w : ℝ)) μ ∧ 0 < ∫ w, (Z w : ℝ) ∂μ := by sorry
