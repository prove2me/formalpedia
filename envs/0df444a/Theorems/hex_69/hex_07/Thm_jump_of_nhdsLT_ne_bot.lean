-- Prove2me | Theorems.hex_69.hex_07.Thm_jump_of_nhdsLT_ne_bot
-- name    : jump_of_nhdsLT_ne_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:08.444579+00:00
-- url     : https://prove2.me/theorems/69077474-1bf2-4fae-a059-2a99576c9276
-- title:
--   jump of nhds LT ne bot
-- statement:
--   The source theorem `jump_of_nhdsLT_ne_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L127-L130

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

theorem jump_of_nhdsLT_ne_bot (h : 𝓝[<] t ≠ ⊥) :
    Δ f t = f t - Function.leftLim f t := by sorry
