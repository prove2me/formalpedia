-- Prove2me | Theorems.hex_9e.hex_e3.Thm_rightLimWithin_eq_of_tendsto
-- name    : rightLimWithin_eq_of_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:31.10067+00:00
-- url     : https://prove2.me/theorems/9ee37e38-01fb-4c87-be64-0fe8fa26ee79
-- title:
--   right Lim Within eq of tendsto
-- statement:
--   The source theorem `rightLimWithin_eq_of_tendsto` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L97-L101

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

theorem rightLimWithin_eq_of_tendsto [TopologicalSpace α] [OrderTopology α] [T2Space β]
    {f : α → β} {s : Set α} {a : α} {y : β} [h : (𝓝[Ioi a ∩ s] a).NeBot]
    (h' : Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 y)) :
    rightLimWithin f s a = y := by sorry
