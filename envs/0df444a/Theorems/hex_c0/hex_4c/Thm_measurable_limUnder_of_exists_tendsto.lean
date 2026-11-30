-- Prove2me | Theorems.hex_c0.hex_4c.Thm_measurable_limUnder_of_exists_tendsto
-- name    : measurable_limUnder_of_exists_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:40:57.138053+00:00
-- url     : https://prove2.me/theorems/c04c012f-6143-48a1-aeb6-b528e3f97cf5
-- title:
--   measurable lim Under of exists tendsto
-- statement:
--   The source theorem `measurable_limUnder_of_exists_tendsto` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L24-L33

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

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

theorem measurable_limUnder_of_exists_tendsto {ι X E : Type*}
    {mX : MeasurableSpace X} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → X → E} [hE : Nonempty E]
    (h_conv : ∀ x, ∃ c, Tendsto (f · x) l (𝓝 c)) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ limUnder l (f · x)) := by sorry
