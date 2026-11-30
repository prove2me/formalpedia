-- Prove2me | Theorems.hex_ad.hex_f8.Thm_ContinuousWithinAt_jump_eq_zero
-- name    : ContinuousWithinAt.jump_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:14.804586+00:00
-- url     : https://prove2.me/theorems/adf8d0ef-db31-563d-a908-ba35d81ceef3
-- title:
--   Continuous Within At: jump eq zero
-- statement:
--   The source theorem `ContinuousWithinAt.jump_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L152-L156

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

theorem ContinuousWithinAt.jump_eq_zero [T2Space E]
    (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousWithinAt f (Set.Iic t) t) :
    Δ f t = 0 := by sorry
