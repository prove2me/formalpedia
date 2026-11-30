-- Prove2me | Theorems.hex_b4.hex_42.Thm_rightLimWithin_eq_of_nhdsGT_eq_bot
-- name    : rightLimWithin_eq_of_nhdsGT_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:18.348057+00:00
-- url     : https://prove2.me/theorems/b442f9da-0b84-4a34-91e8-f81a3299c1aa
-- title:
--   right Lim Within eq of nhds GT eq bot
-- statement:
--   At a point which is isolated on the right, the within right limit is the value of the
--   function.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L118-L122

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

theorem rightLimWithin_eq_of_nhdsGT_eq_bot [TopologicalSpace α] [OrderTopology α] (f : α → β)
    (s : Set α) {a : α} (h : 𝓝[>] a = ⊥) : rightLimWithin f s a = f a := by sorry
