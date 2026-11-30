-- Prove2me | Theorems.hex_56.hex_eb.Thm_ProbabilityTheory_isLocalizingSequence_localizingSequenceOfProp
-- name    : ProbabilityTheory.isLocalizingSequence_localizingSequenceOfProp
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:39:05.809646+00:00
-- url     : https://prove2.me/theorems/56eb920b-3b08-47ce-ae7d-59d39e759a31
-- title:
--   Probability Theory: is Localizing Sequence localizing Sequence Of Prop
-- statement:
--   The source theorem `ProbabilityTheory.isLocalizingSequence_localizingSequenceOfProp` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingSequence.lean#L161-L171

import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

/-! # Localizing sequences of stopping times

-/


open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

/-! The lemmas of this section with a name ending in `'` are versions of the Mathlib lemmas of the
same name without the hypothesis `DenselyOrdered ι`. They use `IsStoppingTime.biInf'`. -/

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

section

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [NoMaxOrder ι] [Zero E]

end

end ConditionallyCompleteLinearOrderBot





variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

variable [TopologicalSpace ι] [OrderTopology ι]

theorem ProbabilityTheory.isLocalizingSequence_localizingSequenceOfProp [𝓕.IsComplete P] {p : (ι → E) → Prop}
    (hpX : ∀ᵐ ω ∂P, p (X · ω)) :
    IsLocalizingSequence 𝓕 (LocalizingSequenceOfProp X p) P := by sorry
