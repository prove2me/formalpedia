-- Prove2me | Theorems.hex_99.hex_5d.Thm_lpNorm_rpow_nnreal_eq_integral
-- name    : lpNorm_rpow_nnreal_eq_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:03.982504+00:00
-- url     : https://prove2.me/theorems/995d4885-6642-5a0f-b922-f574ccef7359
-- title:
--   lp Norm rpow nnreal eq integral
-- statement:
--   The source theorem `lpNorm_rpow_nnreal_eq_integral` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Analysis.lean#L49-L56

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem lpNorm_rpow_nnreal_eq_integral {α ε : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup ε] {f : α → ε} {p : ℝ≥0} (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) :
    (lpNorm f p μ) ^ (p : ℝ) = ∫ a, ‖f a‖ ^ (p : ℝ) ∂μ := by sorry
