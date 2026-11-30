-- Prove2me | Theorems.hex_c9.hex_80.Thm_leftLim_congr_u0027__p2m_911044c97ae3
-- name    : leftLim_congr_u0027__p2m_911044c97ae3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:03.067678+00:00
-- url     : https://prove2.me/theorems/c9800771-4cad-4a6a-91d0-eb54aedcf53c
-- title:
--   left Lim congr
-- statement:
--   The source theorem `leftLim_congr'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L81-L93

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

theorem leftLim_congr_u0027__p2m_911044c97ae3 {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h_ne_bot : 𝓝[<] t ≠ ⊥) (h : f =ᶠ[𝓝[<] t] g) (ht : f t = g t) :
    Function.leftLim f t = Function.leftLim g t := by sorry
