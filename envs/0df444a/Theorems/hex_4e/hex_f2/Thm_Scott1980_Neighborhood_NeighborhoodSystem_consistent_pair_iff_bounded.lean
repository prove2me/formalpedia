-- Prove2me | Theorems.hex_4e.hex_f2.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_pair_iff_bounded
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.consistent_pair_iff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:54.255683+00:00
-- url     : https://prove2.me/theorems/4ef27410-528c-5667-87bc-d65ffb347892
-- title:
--   Neighborhood System: consistent pair iff bounded
-- statement:
--   **Exercise 1.27 — "boundedness is for elements what consistency is for neighbourhoods".**
--   For `U, W ∈ 𝒟`, the pair `⟨U, W⟩` is consistent in `𝒟` iff `{↑U, ↑W}` is bounded in `|𝒟|`.
--
--   `→` packages the consistency witness `Z` into the principal filter `↑Z`, which lies above both
--   `↑U` and `↑W` (via `principal_le_iff`). `←` uses that any bound `y` contains both `U` and `W`,
--   hence `U ∩ W ∈ y ⊆ 𝒟`, giving `U ∩ W` as the consistency witness.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L86-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L86-L107

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.consistent_pair_iff_bounded {U W : Set α} (hU : V.mem U) (hW : V.mem W) :
    V.Consistent (pairSeq U W) 2 ↔ V.Bounded {V.principal hU, V.principal hW} := by sorry
