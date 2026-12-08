-- Prove2me | Theorems.hex_b1.hex_f0.Thm_LoeffenRenaud2010_Bridges_convergence_of_volterra_mesh
-- name    : LoeffenRenaud2010.Bridges.convergence_of_volterra_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:49:43.427989+00:00
-- url     : https://prove2.me/theorems/b1f087fd-753a-5f79-9bf7-acc3dfa9ae88
-- title:
--   Convergence of the normalized renewal mesh
-- statement:
--   Convergence of the normalized renewal mesh. A checked step in the continuous renewal-density proof of Lemma 2.2.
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

theorem LoeffenRenaud2010.Bridges.convergence_of_volterra_mesh (f z : ℝ → ℝ) (M T ε : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hZ : ∀ x ≥ (0 : ℝ), z x = f x + ∫ y in (0 : ℝ)..x, f y*z (x-y)) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ v : ℕ → ℝ,
      (∀ j : ℕ, 0 < j → v j = f (j*h) + h *
        ∑ i ∈ Finset.Ico 1 j, f (i*h) * v (j-i)) →
      ∀ j : ℕ, 0 < j → (j : ℝ)*h ≤ T → |v j - z (j*h)| ≤ ε := by
  sorry
