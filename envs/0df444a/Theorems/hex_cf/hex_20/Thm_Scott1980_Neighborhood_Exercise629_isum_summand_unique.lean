-- Prove2me | Theorems.hex_cf.hex_20.Thm_Scott1980_Neighborhood_Exercise629_isum_summand_unique
-- name    : Scott1980.Neighborhood.Exercise629.isum_summand_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:10.71795+00:00
-- url     : https://prove2.me/theorems/cf20d996-ca1f-551d-9872-08a546291290
-- title:
--   Exercise629: isum summand unique
-- statement:
--   **Exercise 6.29 — a sum element reaches at most one summand.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L480-L494
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise629.lean#L480-L494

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

theorem Scott1980.Neighborhood.Exercise629.isum_summand_unique {hne : ∀ i, ∀ X : Set (α i), (D i).mem X → X.Nonempty}
    (z : (isum D hne).Element) {i j : ι} {X : Set (α i)} {Y : Set (α j)}
    (hX : z.mem (injI i X)) (hY : z.mem (injI j Y)) : i = j := by sorry
