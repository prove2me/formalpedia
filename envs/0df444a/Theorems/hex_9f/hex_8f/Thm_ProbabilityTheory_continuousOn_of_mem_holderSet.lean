-- Prove2me | Theorems.hex_9f.hex_8f.Thm_ProbabilityTheory_continuousOn_of_mem_holderSet
-- name    : ProbabilityTheory.continuousOn_of_mem_holderSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:20.976584+00:00
-- url     : https://prove2.me/theorems/9f8fd3f4-d8fd-4510-bedb-6315c9c5469f
-- title:
--   Probability Theory: continuous On of mem holder Set
-- statement:
--   The source theorem `ProbabilityTheory.continuousOn_of_mem_holderSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L364-L368

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

theorem ProbabilityTheory.continuousOn_of_mem_holderSet (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    ContinuousOn (fun (t : T') ↦ X t ω) {x : T' | ↑x ∈ U} := by sorry
