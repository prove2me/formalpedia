-- Prove2me | Theorems.hex_c3.hex_5c.Thm_Kyprianou_Ch05_WorkerG_finiteRecordJointEvent
-- name    : Kyprianou.Ch05.WorkerG.finiteRecordJointEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:31.078183+00:00
-- url     : https://prove2.me/theorems/c35cd4cb-87d8-5cf6-9b7d-399c869c7992
-- title:
--   Finite record joint event
-- statement:
--   The physical passage event on a finite strict record path is exactly the union of the record crossing cells, for arbitrary overshoot/drawdown sets.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.finiteRecordJointEvent
    {Ω : Type} (Y : NNReal → Ω → ℝ) (w : Ω)
    (T : ℕ → NNReal) (S : ℕ → ℝ) (N : ℕ) (x : ℝ) (hx : 0 < x)
    (hS0 : S 0 = 0) (hS : ∀ k, Y (T k) w = S k)
    (hT : ∀ n < N, T n < T (n+1))
    (hBefore : ∀ n < N, ∀ t, t < T (n+1) → Y t w ≤ S n)
    (hMax : ∀ t, Y t w ≤ S N)
    (A B : Set ℝ) :
    (PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B) ↔
    ∃ n : ℕ, n < N ∧ S n ≤ x ∧ x < S (n+1) ∧
      S (n+1)-x ∈ A ∧ x-S n ∈ B := by sorry
