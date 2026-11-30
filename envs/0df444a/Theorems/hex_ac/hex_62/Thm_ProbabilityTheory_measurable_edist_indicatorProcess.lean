-- Prove2me | Theorems.hex_ac.hex_62.Thm_ProbabilityTheory_measurable_edist_indicatorProcess
-- name    : ProbabilityTheory.measurable_edist_indicatorProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:45.676087+00:00
-- url     : https://prove2.me/theorems/ac62605c-d88c-40f9-8833-f0cce9ef6c38
-- title:
--   Probability Theory: measurable edist indicator Process
-- statement:
--   The source theorem `ProbabilityTheory.measurable_edist_indicatorProcess` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L143-L153

import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}



variable {A : Set Ω} [hE : Nonempty E]

theorem ProbabilityTheory.measurable_edist_indicatorProcess {T₁ T₂ : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ : T₁ → Ω → E} {X₂ : T₂ → Ω → E}
    (hX₁ : ∀ t, Measurable (X₁ t)) (hX₂ : ∀ t, Measurable (X₂ t))
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (s : T₁) (t : T₂) :
    Measurable (fun ω ↦ edist (indicatorProcess X₁ A₁ s ω) (indicatorProcess X₂ A₂ t ω)) := by sorry
