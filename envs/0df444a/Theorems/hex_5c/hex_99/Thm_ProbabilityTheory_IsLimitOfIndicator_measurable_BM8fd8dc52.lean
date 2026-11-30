-- Prove2me | Theorems.hex_5c.hex_99.Thm_ProbabilityTheory_IsLimitOfIndicator_measurable_BM8fd8dc52
-- name    : ProbabilityTheory.IsLimitOfIndicator.measurable_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:18:59.646745+00:00
-- url     : https://prove2.me/theorems/5c990451-1c23-5eb7-ac5e-97c61baf1074
-- title:
--   Probability Theory Is Limit Of Indicator: measurable
-- statement:
--   The source theorem `ProbabilityTheory.IsLimitOfIndicator.measurable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L171-L186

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

theorem ProbabilityTheory.IsLimitOfIndicator.measurable_BM8fd8dc52 [MeasurableSpace E] [BorelSpace E] {Y X : T → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hY : IsLimitOfIndicator Y X P U) (t : T) :
    Measurable (Y t) := by sorry
