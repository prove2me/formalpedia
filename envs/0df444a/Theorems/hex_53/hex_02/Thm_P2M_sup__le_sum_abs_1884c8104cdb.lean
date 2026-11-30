-- Prove2me | Theorems.hex_53.hex_02.Thm_P2M_sup__le_sum_abs_1884c8104cdb
-- name    : P2M_sup__le_sum_abs_1884c8104cdb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:15.866093+00:00
-- url     : https://prove2.me/theorems/5302ef4c-4374-514e-b153-a36f08ec08bf
-- title:
--   P2 M sup  le sum abs 1884c8104cdb: P2 M sup  le sum abs 1884c8104cdb
-- statement:
--   Upper bound `sup' f ≤ ∑ |fᵢ|` for finite sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L108-L113
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L108-L113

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

theorem P2M_sup__le_sum_abs_1884c8104cdb {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} :
    s.sup' hs f ≤ ∑ i ∈ s, |f i| := by sorry

alias «sup'_le_sum_abs» := P2M_sup__le_sum_abs_1884c8104cdb
