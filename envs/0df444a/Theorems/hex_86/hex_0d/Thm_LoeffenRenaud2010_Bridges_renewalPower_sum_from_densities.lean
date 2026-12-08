-- Prove2me | Theorems.hex_86.hex_0d.Thm_LoeffenRenaud2010_Bridges_renewalPower_sum_from_densities
-- name    : LoeffenRenaud2010.Bridges.renewalPower_sum_from_densities
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:31:22.145623+00:00
-- url     : https://prove2.me/theorems/860d42f9-a306-5d89-9163-caf47ed8087c
-- title:
--   Integrating the convolution density gives the source renewal series
-- statement:
--   Integrating the convolution density gives the source renewal series. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.renewalPower_sum_from_densities (f g : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (heq : EqOn g f (Ioi 0)) (hg : ContinuousOn g (Ici 0))
    (hF : ∀ n, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ M * M^n * x^n / (n.factorial : ℝ))
    (h0 : ∀ x ≥ (0 : ℝ), F 0 x = g x)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * g y) :
    ∀ x ≥ (0 : ℝ), Summable (fun n => LoeffenRenaud2010.renewalPower f n x) ∧
      IntervalIntegrable (fun t => ∑' n, F n t) volume 0 x ∧
      (∑' n, LoeffenRenaud2010.renewalPower f n x) = 1 + ∫ t in (0 : ℝ)..x, ∑' n, F n t := by
  sorry
