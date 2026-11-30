-- Prove2me | Theorems.hex_b3.hex_b3.Thm_leftLim_add_jump_of_ne_bot
-- name    : leftLim_add_jump_of_ne_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:08.151047+00:00
-- url     : https://prove2.me/theorems/b3b302fe-4a67-4bc0-8756-6badce63aef7
-- title:
--   left Lim add jump of ne bot
-- statement:
--   The source theorem `leftLim_add_jump_of_ne_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L136-L139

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

theorem leftLim_add_jump_of_ne_bot {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : 𝓝[<] t ≠ ⊥) :
    leftLim f t + Δ f t = f t := by sorry
