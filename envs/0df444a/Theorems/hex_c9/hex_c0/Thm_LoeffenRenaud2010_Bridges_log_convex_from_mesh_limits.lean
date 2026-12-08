-- Prove2me | Theorems.hex_c9.hex_c0.Thm_LoeffenRenaud2010_Bridges_log_convex_from_mesh_limits
-- name    : LoeffenRenaud2010.Bridges.log_convex_from_mesh_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:32:28.649612+00:00
-- url     : https://prove2.me/theorems/c9c0f466-f757-5e6c-bdc7-34919edbc1bc
-- title:
--   Limits of positive log-convex meshes are log-convex
-- statement:
--   Limits of positive log-convex meshes are log-convex. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.log_convex_from_mesh_limits (z : ℝ → ℝ)
    (hz : ∀ x > 0, 0 < z x) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (v : ℕ → ℕ → ℝ) (hv : ∀ (n j : ℕ), 0 < j → 0 < v n j)
    (hLC : ∀ (n j : ℕ), 0 < j → (v n (j+1))^2 ≤ v n j * v n (j+2))
    (I : ℝ → ℕ → ℕ)
    (hI : ∀ x > 0, ∀ᶠ n in Filter.atTop, 0 < I x n)
    (hC : ∀ x > 0, Filter.Tendsto (fun n => (I x n : ℝ)*h n) Filter.atTop (nhds x))
    (hV : ∀ x > 0, Filter.Tendsto (fun n => v n (I x n)) Filter.atTop (nhds (z x))) :
    ConvexOn ℝ (Ioi 0) (fun x => Real.log (z x)) := by
  sorry
