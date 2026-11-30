-- Prove2me | Theorems.hex_89.hex_76.Thm_rightLimWithin_eq_of_eq_bot
-- name    : rightLimWithin_eq_of_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:15.254048+00:00
-- url     : https://prove2.me/theorems/8976f3e6-de53-5111-be55-1512a3ff6108
-- title:
--   right Lim Within eq of eq bot
-- statement:
--   The source theorem `rightLimWithin_eq_of_eq_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L108-L110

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

theorem rightLimWithin_eq_of_eq_bot [TopologicalSpace α] [OrderTopology α] (f : α → β)
    {s : Set α} {a : α} (h : 𝓝[Ioi a ∩ s] a = ⊥) : rightLimWithin f s a = f a := by sorry
