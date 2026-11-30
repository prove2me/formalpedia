-- Prove2me | Theorems.hex_54.hex_98.Thm_ProbabilityTheory_uniformContinuousOn_holderModification
-- name    : ProbabilityTheory.uniformContinuousOn_holderModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:13:15.683374+00:00
-- url     : https://prove2.me/theorems/5498bac3-5dea-4a57-9e8b-f55aabd61c0b
-- title:
--   Probability Theory: uniform Continuous On holder Modification
-- statement:
--   The source theorem `ProbabilityTheory.uniformContinuousOn_holderModification` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L521-L528

import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52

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

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

omit [MeasurableSpace E] [BorelSpace E] in
theorem ProbabilityTheory.uniformContinuousOn_holderModification
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β)
    (ω : Ω) :
    UniformContinuousOn (fun t : T ↦ holderModification X β p U t ω) U := by sorry
