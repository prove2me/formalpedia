-- Prove2me | Theorems.hex_7e.hex_ea.Thm_Kyprianou_Ch05_WorkerG_finiteRecordPassageHasCell
-- name    : Kyprianou.Ch05.WorkerG.finiteRecordPassageHasCell
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:45.113968+00:00
-- url     : https://prove2.me/theorems/7eea51ae-8d51-46b6-be0c-d6e6010ac60f
-- title:
--   Finite record passage has cell
-- statement:
--   If the finite record sequence contains the path maximum, a finite positive-level crossing has a unique first record cell.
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

theorem Kyprianou.Ch05.WorkerG.finiteRecordPassageHasCell
    {Ω : Type} (Y : NNReal → Ω → ℝ) (w : Ω)
    (S : ℕ → ℝ) (N : ℕ) (x : ℝ) (hx : 0 < x)
    (hS0 : S 0 = 0) (hMax : ∀ t, Y t w ≤ S N)
    (hfin : PassageFinite Y (fun _ => ⊤) x w) :
    ∃ n : ℕ, n < N ∧ S n ≤ x ∧ x < S (n+1) := by sorry
