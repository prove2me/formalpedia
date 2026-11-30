-- Prove2me | Theorems.hex_8e.hex_b6.Thm_P2M_exp_sup__le_sum_152c1903acbb
-- name    : P2M_exp_sup__le_sum_152c1903acbb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:15.838596+00:00
-- url     : https://prove2.me/theorems/8eb6eb1a-974f-5387-9dc1-60ee7bf9d8b9
-- title:
--   P2 M exp sup  le sum 152c1903acbb: P2 M exp sup  le sum 152c1903acbb
-- statement:
--   Soft-max bound: `exp(sup' f) ≤ ∑ exp(fᵢ)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L120-L124
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L120-L124

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem P2M_exp_sup__le_sum_152c1903acbb {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    exp (s.sup' hs f) ≤ ∑ i ∈ s, exp (f i) := by sorry

alias «exp_sup'_le_sum» := P2M_exp_sup__le_sum_152c1903acbb
