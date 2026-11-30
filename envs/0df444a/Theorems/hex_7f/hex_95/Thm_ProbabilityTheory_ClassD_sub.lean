-- Prove2me | Theorems.hex_7f.hex_95.Thm_ProbabilityTheory_ClassD_sub
-- name    : ProbabilityTheory.ClassD.sub
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:11.005082+00:00
-- url     : https://prove2.me/theorems/7f959ad1-3627-4cb2-9a84-777cf2ad458a
-- title:
--   Probability Theory Class D: sub
-- statement:
--   The source theorem `ProbabilityTheory.ClassD.sub` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L158-L161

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

theorem ProbabilityTheory.ClassD.sub {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X - Y) 𝓕 P := by sorry
