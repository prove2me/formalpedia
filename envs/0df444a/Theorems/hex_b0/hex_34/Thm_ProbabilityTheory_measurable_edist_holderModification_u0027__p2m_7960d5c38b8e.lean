-- Prove2me | Theorems.hex_b0.hex_34.Thm_ProbabilityTheory_measurable_edist_holderModification_u0027__p2m_7960d5c38b8e
-- name    : ProbabilityTheory.measurable_edist_holderModification_u0027__p2m_7960d5c38b8e
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:56:05.473854+00:00
-- url     : https://prove2.me/theorems/b034d04e-1c07-412f-aceb-077cadd2f2b2
-- title:
--   Probability Theory: measurable edist holder Modification
-- statement:
--   The source theorem `ProbabilityTheory.measurable_edist_holderModification'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L591-L601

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

theorem ProbabilityTheory.measurable_edist_holderModification_u0027__p2m_7960d5c38b8e {β₁ β₂ : ℝ≥0}
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < (q - d) / p)
    (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < (q - d) / p)
    (s t : T) :
    Measurable (fun ω ↦ edist (holderModification X β₁ p U s ω)
      (holderModification X β₂ p U t ω)) := by sorry
