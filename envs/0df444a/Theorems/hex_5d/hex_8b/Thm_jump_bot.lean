-- Prove2me | Theorems.hex_5d.hex_8b.Thm_jump_bot
-- name    : jump_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:03.991251+00:00
-- url     : https://prove2.me/theorems/5d8b842f-37f1-43c6-ac30-bbd16048a223
-- title:
--   jump bot
-- statement:
--   The source theorem `jump_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L123-L125

import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

theorem jump_bot {T : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace T]
    [OrderTopology T] {f : T → E} :
    Δ f ⊥ = 0 := by sorry
