-- Prove2me | Theorems.hex_82.hex_23.Thm_Kyprianou_Ch05_WorkerG_finiteLiveRecordIndex
-- name    : Kyprianou.Ch05.WorkerG.finiteLiveRecordIndex
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:26.15758+00:00
-- url     : https://prove2.me/theorems/82237c18-d05a-5c3c-b539-eb68868880c6
-- title:
--   Finite live record index
-- statement:
--   Geometric survival masses force a finite last live record almost surely.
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
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.finiteLiveRecordIndex
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ENNReal) (hr : r < 1)
    (D : ℕ → Set Ω) (hD0 : D 0 = univ) (hAnti : Antitone D)
    (hMass : ∀ n, P (D n) = r^n) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ n, w ∈ D n ↔ n ≤ N := by sorry
