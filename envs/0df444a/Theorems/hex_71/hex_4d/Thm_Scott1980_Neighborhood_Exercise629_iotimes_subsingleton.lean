-- Prove2me | Theorems.hex_71.hex_4d.Thm_Scott1980_Neighborhood_Exercise629_iotimes_subsingleton
-- name    : Scott1980.Neighborhood.Exercise629.iotimes_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:17.752464+00:00
-- url     : https://prove2.me/theorems/714dd4d4-3a11-524a-90a8-dc9d924073b1
-- title:
--   Exercise629: iotimes subsingleton
-- statement:
--   **Exercise 6.29 — the infinite smash collapses to one point.** Its element domain is a
--   singleton (`⊥` only), so `⊗` has no sensible infinitary generalization.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L598-L605
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L598-L605

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic
import Definitions.hex_57.hex_7c.Def_Scott1980_Neighborhood_Exercise629
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Exercise629
universe u v
variable {ι : Type u} {α : ι → Type v}
variable {D : ∀ i, NeighborhoodSystem (α i)}

theorem Scott1980.Neighborhood.Exercise629.iotimes_subsingleton [Infinite ι] (D : ∀ i, NeighborhoodSystem (α i)) :
    Subsingleton (iotimes D).Element := by sorry
