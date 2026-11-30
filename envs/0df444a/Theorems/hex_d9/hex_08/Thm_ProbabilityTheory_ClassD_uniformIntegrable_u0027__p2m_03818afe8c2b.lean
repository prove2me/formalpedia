-- Prove2me | Theorems.hex_d9.hex_08.Thm_ProbabilityTheory_ClassD_uniformIntegrable_u0027__p2m_03818afe8c2b
-- name    : ProbabilityTheory.ClassD.uniformIntegrable_u0027__p2m_03818afe8c2b
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:05.869789+00:00
-- url     : https://prove2.me/theorems/d908fc3b-a539-5d97-bf5f-8dd2e5184d19
-- title:
--   Probability Theory Class D: uniform Integrable
-- statement:
--   The source theorem `ProbabilityTheory.ClassD.uniformIntegrable'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L196-L200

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

theorem ProbabilityTheory.ClassD.uniformIntegrable_u0027__p2m_03818afe8c2b (hX : ClassD X 𝓕 P) : UniformIntegrable X 1 P := by sorry
