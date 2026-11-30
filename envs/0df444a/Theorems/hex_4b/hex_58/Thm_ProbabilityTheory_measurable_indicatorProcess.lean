-- Prove2me | Theorems.hex_4b.hex_58.Thm_ProbabilityTheory_measurable_indicatorProcess
-- name    : ProbabilityTheory.measurable_indicatorProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:48.072655+00:00
-- url     : https://prove2.me/theorems/4b58bcf0-dc95-5f73-89d8-953d48855814
-- title:
--   Probability Theory: measurable indicator Process
-- statement:
--   The source theorem `ProbabilityTheory.measurable_indicatorProcess` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L113-L116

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

theorem ProbabilityTheory.measurable_indicatorProcess [MeasurableSpace E] {A : Set Ω}
    (hA : MeasurableSet A) (hX : ∀ t, Measurable (X t)) (t : T) :
    Measurable (indicatorProcess X A t) := by sorry
