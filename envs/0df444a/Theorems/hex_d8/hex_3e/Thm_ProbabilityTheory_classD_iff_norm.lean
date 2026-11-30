-- Prove2me | Theorems.hex_d8.hex_3e.Thm_ProbabilityTheory_classD_iff_norm
-- name    : ProbabilityTheory.classD_iff_norm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:08.602254+00:00
-- url     : https://prove2.me/theorems/d83eb9f1-e7ce-427f-b2a8-b3110377e478
-- title:
--   Probability Theory: class D iff norm
-- statement:
--   The source theorem `ProbabilityTheory.classD_iff_norm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L246-L269

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs



variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}



variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

theorem ProbabilityTheory.classD_iff_norm [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassD X 𝓕 P ↔ ClassD (fun t ω ↦ ‖X t ω‖) 𝓕 P := by sorry
