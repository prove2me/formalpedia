-- Prove2me | Theorems.hex_93.hex_a2.Thm_LoeffenRenaud2010_Bridges_uniform_volterra_riemann_error
-- name    : LoeffenRenaud2010.Bridges.uniform_volterra_riemann_error
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:48:53.6844+00:00
-- url     : https://prove2.me/theorems/93a241aa-347a-5edd-9187-10634c11e33a
-- title:
--   Uniform quadrature error for the continuous renewal convolution
-- statement:
--   Uniform quadrature error for the continuous renewal convolution. A checked step in the continuous renewal-density proof of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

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

theorem LoeffenRenaud2010.Bridges.uniform_volterra_riemann_error (f z : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (h : ℝ) (N : ℕ), 0 < h → h < δ → (N : ℝ)*h ≤ T →
      |(∫ y in (0 : ℝ)..(N*h), f y * z ((N : ℝ)*h-y)) -
        h * ∑ i ∈ Finset.range N, f (i*h) * z ((N : ℝ)*h-i*h)| ≤ ε := by
  sorry
