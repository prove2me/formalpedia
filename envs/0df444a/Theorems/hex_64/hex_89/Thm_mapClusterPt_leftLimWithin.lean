-- Prove2me | Theorems.hex_64.hex_89.Thm_mapClusterPt_leftLimWithin
-- name    : mapClusterPt_leftLimWithin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:10.536677+00:00
-- url     : https://prove2.me/theorems/6489be01-b715-41dc-ade4-73d48345e1da
-- title:
--   map Cluster Pt left Lim Within
-- statement:
--   The within left limit is a cluster point of `f` along the closed left within-neighbourhood,
--   provided `a ∈ s`.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L174-L190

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

theorem mapClusterPt_leftLimWithin [TopologicalSpace α] [OrderTopology α]
    (f : α → β) {s : Set α} {a : α} (ha : a ∈ s) :
    MapClusterPt (leftLimWithin f s a) (𝓝[Iic a ∩ s] a) f := by sorry
