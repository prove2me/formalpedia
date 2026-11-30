-- Prove2me | Theorems.hex_9a.hex_bb.Thm_ProbabilityTheory_ClassD_add
-- name    : ProbabilityTheory.ClassD.add
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:19.698295+00:00
-- url     : https://prove2.me/theorems/9abbb8bd-e434-4329-8a48-9aaed75c46d6
-- title:
--   Probability Theory Class D: add
-- statement:
--   The source theorem `ProbabilityTheory.ClassD.add` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L149-L152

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



variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

theorem ProbabilityTheory.ClassD.add {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X + Y) 𝓕 P := by sorry
