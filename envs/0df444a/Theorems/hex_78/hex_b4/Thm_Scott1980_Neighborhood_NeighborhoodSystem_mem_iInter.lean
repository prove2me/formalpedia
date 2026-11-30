-- Prove2me | Theorems.hex_78.hex_b4.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iInter
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:46.561755+00:00
-- url     : https://prove2.me/theorems/78b4360b-98e6-55bb-91af-bc7b51692db0
-- title:
--   Neighborhood System: mem i Inter
-- statement:
--   The Neighborhood System construction uses the mem i Inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L49-L50
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L49-L50

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter (x : ℕ → V.Element) {X : Set α} :
    (V.iInter x).mem X ↔ ∀ n, (x n).mem X := by sorry
