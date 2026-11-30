-- Prove2me | Theorems.hex_c6.hex_c8.Thm_MarkovProcess_tendsto_edist_unitDyadicFloorValue_unitIccOfNNRat
-- name    : MarkovProcess.tendsto_edist_unitDyadicFloorValue_unitIccOfNNRat
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-28T14:17:16.937189+00:00
-- url     : https://prove2.me/theorems/c6c88cd7-4c07-41eb-957e-30a92283f05c
-- title:
--   The dyadic-floor times converge to the represented nonnegative rational time
-- statement:
--   The dyadic-floor times converge to the represented nonnegative rational time.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/blob/1f8060caa137731fa08029592019eeaf9d997fe5/MarkovProcess/Continuity/DyadicFloor.lean#L657-L672

import Definitions.hex_e1.hex_50.Def_MarkovProcess_Continuity_DyadicChaining
import Definitions.hex_29.hex_6a.Def_MarkovProcess_Continuity_DyadicFloor
import Definitions.hex_2f.hex_9a.Def_MarkovProcess_Continuity_DyadicIncrements
import Definitions.hex_b2.hex_66.Def_MarkovProcess_Time_FiniteGridIncrement
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Process.Kolmogorov
open MarkovProcess
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Dyadic floor approximation and the unit-interval continuous modification

This file merges the following former modules, one section each:

* `DyadicFloorApproximation`: Left dyadic approximations of unit-interval times
* `DyadicFloorPair`: Comparing two dyadic floor approximations
* `DyadicFloorSampleCauchy`: Cauchy control of dyadic floor samples
* `DyadicFloorDenseTime`: Dyadic floor samples at dyadic times
* `DyadicFloorSampleLimit`: Limits of dyadic floor samples
* `DyadicFloorLimitControl`: Uniform control of dyadic floor-sample limits
* `DyadicFloorLimitPath`: The canonical unit-interval dyadic-floor limit path
* `DyadicFloorConvergenceInMeasure`: Convergence in measure of dyadic floor samples
* `DyadicFloorUnitModification`: A continuous modification on the unit interval
-/




noncomputable section


















open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


noncomputable section












open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E]










noncomputable section


















open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E] [T2Space E] [CompleteSpace E]





open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


noncomputable section

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E]












open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


noncomputable section

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [PseudoMetricSpace E] [CompleteSpace E]














open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [PseudoEMetricSpace E]

theorem MarkovProcess.tendsto_edist_unitDyadicFloorValue_unitIccOfNNRat
    (t : NNRat) (ht : t ≤ 1) :
    Tendsto (fun n ↦ edist (unitDyadicFloorValue n (unitIccOfNNRat t ht)) t)
      atTop (nhds 0) := by sorry
