-- Prove2me | Theorems.hex_c5.hex_90.Thm_Scott1980_Neighborhood_NeighborhoodSystem_iInter_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.iInter_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:22.877123+00:00
-- url     : https://prove2.me/theorems/c590d4ad-7487-5b11-af6c-00ce21451ef3
-- title:
--   Neighborhood System: i Inter le
-- statement:
--   `⋂ₙ xₙ ⊑ xₙ`: the intersection approximates every member of the sequence.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L53-L54
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L53-L54

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.iInter_le (x : ℕ → V.Element) (n : ℕ) : V.iInter x ≤ x n := by sorry
