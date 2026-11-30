-- Prove2me | Theorems.hex_d4.hex_8c.Thm_Scott1980_Neighborhood_NeighborhoodSystem_specializes_iff_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.specializes_iff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:46.622218+00:00
-- url     : https://prove2.me/theorems/d48c6bf4-c868-4892-b20c-34d69f95f8f6
-- title:
--   Neighborhood System: specializes iff le
-- statement:
--   The approximation order `⊑` is the opposite of Mathlib's specialization preorder `⤳`:
--   `y ⤳ x ↔ x ⊑ y`. (Scott's (iii) says exactly that `⊑` is the specialization order of this
--   topology.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L145-L147
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L145-L147

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.specializes_iff_le (x y : V.Element) : y ⤳ x ↔ x ≤ y := by sorry
