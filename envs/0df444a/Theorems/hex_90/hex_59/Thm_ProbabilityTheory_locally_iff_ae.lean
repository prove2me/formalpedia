-- Prove2me | Theorems.hex_90.hex_59.Thm_ProbabilityTheory_locally_iff_ae
-- name    : ProbabilityTheory.locally_iff_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:49:34.518032+00:00
-- url     : https://prove2.me/theorems/9059fcf0-612e-577d-a35e-00ed17f3c34d
-- title:
--   Probability Theory: locally iff ae
-- statement:
--   The source theorem `ProbabilityTheory.locally_iff_ae` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Locally.lean#L126-L129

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





variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

theorem ProbabilityTheory.locally_iff_ae [𝓕.IsComplete P] (p : (ι → E) → ι → Prop) (hp_zero : ∀ i, p 0 i)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i)) :
    Locally (fun X ↦ ∀ ω i, p (X · ω) i) 𝓕 X P ↔ ∀ᵐ ω ∂P, ∀ i, p (X · ω) i := by sorry
