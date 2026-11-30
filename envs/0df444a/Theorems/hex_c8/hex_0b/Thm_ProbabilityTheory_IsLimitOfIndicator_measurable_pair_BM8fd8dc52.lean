-- Prove2me | Theorems.hex_c8.hex_0b.Thm_ProbabilityTheory_IsLimitOfIndicator_measurable_pair_BM8fd8dc52
-- name    : ProbabilityTheory.IsLimitOfIndicator.measurable_pair_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:18:58.188216+00:00
-- url     : https://prove2.me/theorems/c80b2698-e089-49a9-865a-bee3d20e455f
-- title:
--   Probability Theory Is Limit Of Indicator: measurable pair
-- statement:
--   The source theorem `ProbabilityTheory.IsLimitOfIndicator.measurable_pair` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L251-L325

import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52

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

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

theorem ProbabilityTheory.IsLimitOfIndicator.measurable_pair_BM8fd8dc52
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {Y X Z X' : T → Ω → E} {U₁ U₂ : Set T}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    (hY : IsLimitOfIndicator Y X P U₁) (hZ : IsLimitOfIndicator Z X' P U₂)
    (s t : T) :
    Measurable[_, borel (E × E)] (fun ω ↦ (Y s ω, Z t ω)) := by sorry
