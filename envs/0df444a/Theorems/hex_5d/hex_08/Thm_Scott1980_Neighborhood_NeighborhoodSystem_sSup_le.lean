-- Prove2me | Theorems.hex_5d.hex_08.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sSup_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.sSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:14:02.297135+00:00
-- url     : https://prove2.me/theorems/5d089792-629f-555f-84e8-7822a2fd4097
-- title:
--   Neighborhood System: s Sup le
-- statement:
--   **Exercise 1.27 — `⊔X` is least.** Any upper bound `z` of `X` satisfies `⊔X ⊑ z`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L66-L68
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L66-L68

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.sSup_le (X : Set V.Element) (hX : V.Bounded X) {z : V.Element}
    (hz : ∀ x ∈ X, x ≤ z) : V.sSup X hX ≤ z := by sorry
