-- Prove2me | Theorems.hex_4d.hex_0b.Thm_jump_of_nhdsLT_neBot
-- name    : jump_of_nhdsLT_neBot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:04.926082+00:00
-- url     : https://prove2.me/theorems/4d0bdc74-16a3-442a-a67b-3337fd653c71
-- title:
--   jump of nhds LT ne Bot
-- statement:
--   The source theorem `jump_of_nhdsLT_neBot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L132-L134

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

theorem jump_of_nhdsLT_neBot [h : (𝓝[<] t).NeBot] :
    Δ f t = f t - Function.leftLim f t := by sorry
