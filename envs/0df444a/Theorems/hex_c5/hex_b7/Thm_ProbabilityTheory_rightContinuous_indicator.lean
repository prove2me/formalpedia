-- Prove2me | Theorems.hex_c5.hex_b7.Thm_ProbabilityTheory_rightContinuous_indicator
-- name    : ProbabilityTheory.rightContinuous_indicator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:09:10.934876+00:00
-- url     : https://prove2.me/theorems/c5b774c0-3551-547f-b8e7-3dfe33fd5b45
-- title:
--   Probability Theory: right Continuous indicator
-- statement:
--   The source theorem `ProbabilityTheory.rightContinuous_indicator` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Locally.lean#L320-L325

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

/-! # Local properties of processes

-/


open MeasureTheory Filter
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] [NoMaxOrder ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end ConditionallyCompleteLinearOrderBot

section cadlag

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

section TopologicalSpace

variable [TopologicalSpace E]

variable [𝓕.IsComplete P]

end TopologicalSpace

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NoMaxOrder ι] [NormedAddCommGroup E]
  [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

end ConditionallyCompleteLinearOrderBot

end cadlag



open Function

variable [LinearOrder ι] [NormedAddCommGroup E] {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

theorem ProbabilityTheory.rightContinuous_indicator [TopologicalSpace ι]
    (hC : ∀ ω, IsRightContinuous (X · ω)) (s : Set Ω) (ω : Ω) :
    IsRightContinuous fun t ↦ s.indicator (X t) ω := by sorry
