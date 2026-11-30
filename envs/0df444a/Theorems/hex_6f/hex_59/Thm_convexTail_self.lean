-- Prove2me | Theorems.hex_6f.hex_59.Thm_convexTail_self
-- name    : convexTail_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:27:29.312286+00:00
-- url     : https://prove2.me/theorems/6f59cb92-dd44-4a81-b9ae-16d2368f7fc0
-- title:
--   convex Tail self
-- statement:
--   The source theorem `convexTail_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L157-L158

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal


variable [AddCommGroup E] [Module ℝ E]

theorem convexTail_self (x : ℕ → E) : x ∈ convexTail x := by sorry
