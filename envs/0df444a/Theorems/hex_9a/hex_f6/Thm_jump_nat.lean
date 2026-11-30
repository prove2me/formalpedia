-- Prove2me | Theorems.hex_9a.hex_f6.Thm_jump_nat
-- name    : jump_nat
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:06.053843+00:00
-- url     : https://prove2.me/theorems/9af63b08-46e9-4776-899a-df88ec55c3dc
-- title:
--   jump nat
-- statement:
--   The source theorem `jump_nat` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L141-L145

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

@[simp]
theorem jump_nat {f : ℕ → E} (n : ℕ) : Δ f n = f n - f (n - 1) := by sorry
