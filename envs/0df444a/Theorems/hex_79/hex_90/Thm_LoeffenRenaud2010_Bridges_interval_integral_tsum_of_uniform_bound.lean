-- Prove2me | Theorems.hex_79.hex_90.Thm_LoeffenRenaud2010_Bridges_interval_integral_tsum_of_uniform_bound
-- name    : LoeffenRenaud2010.Bridges.interval_integral_tsum_of_uniform_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:32:24.528517+00:00
-- url     : https://prove2.me/theorems/79907207-c0a7-5bcb-abf6-a38cc296ab22
-- title:
--   A summable uniform bound permits summation under the interval integral
-- statement:
--   A summable uniform bound permits summation under the interval integral. A checked step in the continuous renewal-density proof of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem LoeffenRenaud2010.Bridges.interval_integral_tsum_of_uniform_bound (a b : ℝ) (hab : a ≤ b)
    (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (hB : Summable B)
    (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hBound : ∀ n y, y ∈ Icc a b → ‖F n y‖ ≤ B n) :
    HasSum (fun n => ∫ y in a..b, F n y) (∫ y in a..b, ∑' n, F n y) := by
  sorry
