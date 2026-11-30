-- Prove2me | Theorems.hex_7d.hex_f9.Thm_rightLimWithin_eq_of_isTop
-- name    : rightLimWithin_eq_of_isTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:18.976944+00:00
-- url     : https://prove2.me/theorems/7df9a851-8132-4368-a8ba-191e427bd8cb
-- title:
--   right Lim Within eq of is Top
-- statement:
--   The source theorem `rightLimWithin_eq_of_isTop` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L143-L145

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

theorem rightLimWithin_eq_of_isTop {f : α → β} {s : Set α} {a : α} (ha : IsTop a) :
    rightLimWithin f s a = f a := by sorry
