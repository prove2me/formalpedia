-- Prove2me | Theorems.hex_6f.hex_42.Thm_rightLimWithin_rightLimWithin
-- name    : rightLimWithin_rightLimWithin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:35.293535+00:00
-- url     : https://prove2.me/theorems/6f428bd3-6fcf-4893-8f09-cba2d78c6c55
-- title:
--   right Lim Within right Lim Within
-- statement:
--   The source theorem `rightLimWithin_rightLimWithin` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L320-L324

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

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

theorem rightLimWithin_rightLimWithin [TopologicalSpace α] [OrderTopology α] [T3Space β]
    {f : α → β} {s : Set α} {a : α}
    (h : Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 (rightLimWithin f s a))) :
    rightLimWithin (rightLimWithin f s) s a = rightLimWithin f s a := by sorry
