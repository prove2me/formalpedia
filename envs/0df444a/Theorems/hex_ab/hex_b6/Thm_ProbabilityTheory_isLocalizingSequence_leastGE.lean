-- Prove2me | Theorems.hex_ab.hex_b6.Thm_ProbabilityTheory_isLocalizingSequence_leastGE
-- name    : ProbabilityTheory.isLocalizingSequence_leastGE
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:38:57.676366+00:00
-- url     : https://prove2.me/theorems/abb6be6f-b165-56e5-b91b-8e0bdd25ae0f
-- title:
--   Probability Theory: is Localizing Sequence least GE
-- statement:
--   The source theorem `ProbabilityTheory.isLocalizingSequence_leastGE` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L24-L68

import Definitions.hex_2e.hex_8e.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F000
import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/


open MeasureTheory Function
open scoped Topology

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem ProbabilityTheory.isLocalizingSequence_leastGE {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι]
    (𝓕 : Filtration ι mΩ) {X : ι → Ω → ℝ} (hX1 : StronglyAdapted 𝓕 X)
    (hX2 : ∀ ω, IsCadlag (X · ω)) [𝓕.IsComplete P] [𝓕.IsRightContinuous] [IsFiniteMeasure P] :
    IsLocalizingSequence 𝓕 (fun n => leastGE X n) P := by sorry
