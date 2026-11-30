-- Prove2me | Theorems.hex_5c.hex_bc.Thm_leftLim_congr
-- name    : leftLim_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:03.578068+00:00
-- url     : https://prove2.me/theorems/5cbce4e9-55c3-4f53-8a31-4d818f8a013b
-- title:
--   left Lim congr
-- statement:
--   The source theorem `leftLim_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L95-L102

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim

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

theorem leftLim_congr {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Function.leftLim f t = Function.leftLim g t := by sorry
