-- Prove2me | Theorems.hex_d6.hex_b0.Thm_ProbabilityTheory_StronglyMeasurable_measurableSet_eq_of_continuous
-- name    : ProbabilityTheory.StronglyMeasurable.measurableSet_eq_of_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:23:12.535473+00:00
-- url     : https://prove2.me/theorems/d6b0d421-350d-41fc-8225-564b02477ae3
-- title:
--   Probability Theory Strongly Measurable: measurable Set eq of continuous
-- statement:
--   The source theorem `ProbabilityTheory.StronglyMeasurable.measurableSet_eq_of_continuous` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L1138-L1156

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end PseudoEMetricSpace



variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

omit [MeasurableSpace E] [BorelSpace E] [Nonempty E] [CompleteSpace E] in
theorem ProbabilityTheory.StronglyMeasurable.measurableSet_eq_of_continuous {f g : T → Ω → E}
    (hf : ∀ ω, Continuous (f · ω)) (hg : ∀ ω, Continuous (g · ω))
    (hf_meas : ∀ t, StronglyMeasurable (f t)) (hg_meas : ∀ t, StronglyMeasurable (g t)) :
    MeasurableSet {ω | ∀ t, f t ω = g t ω} := by sorry
