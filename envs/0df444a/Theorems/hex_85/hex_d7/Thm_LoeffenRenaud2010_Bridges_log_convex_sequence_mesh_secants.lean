-- Prove2me | Theorems.hex_85.hex_d7.Thm_LoeffenRenaud2010_Bridges_log_convex_sequence_mesh_secants
-- name    : LoeffenRenaud2010.Bridges.log_convex_sequence_mesh_secants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:30:42.936479+00:00
-- url     : https://prove2.me/theorems/85d77aab-011d-5564-8037-e49392d77474
-- title:
--   A positive log-convex sequence has ordered logarithmic secants
-- statement:
--   A positive log-convex sequence has ordered logarithmic secants. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.log_convex_sequence_mesh_secants (v : ℕ → ℝ)
    (hp : ∀ j : ℕ, 0 < j → 0 < v j)
    (hLC : ∀ j : ℕ, 0 < j → (v (j+1))^2 ≤ v j * v (j+2))
    (h : ℝ) (hh : 0 < h) (i j k : ℕ)
    (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    (Real.log (v j) - Real.log (v i)) / ((j : ℝ)*h - (i : ℝ)*h) ≤
      (Real.log (v k) - Real.log (v j)) / ((k : ℝ)*h - (j : ℝ)*h) := by
  sorry
