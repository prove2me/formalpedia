-- Prove2me | Theorems.hex_b5.hex_85.Thm_exists_modification_on_of_edist_modification_on
-- name    : exists_modification_on_of_edist_modification_on
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:09.535839+00:00
-- url     : https://prove2.me/theorems/b5856120-983b-4723-8b2a-b07218da6271
-- title:
--   exists modification on of edist modification on
-- statement:
--   The source theorem `exists_modification_on_of_edist_modification_on` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L185-L201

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

theorem exists_modification_on_of_edist_modification_on {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : T → Ω → E} (hY : ∀ t, Measurable (Y t)) {U : Set T}
    (h_edist : ∀ t ∈ U, ∀ᵐ ω ∂P, edist (Y t ω) (X t ω) = 0) :
    ∃ Z : T → Ω → E, (∀ t, Measurable (Z t)) ∧ (∀ t, ∀ ω, edist (Z t ω) (Y t ω) = 0) ∧
      ∀ t ∈ U, Z t =ᵐ[P] X t := by sorry
