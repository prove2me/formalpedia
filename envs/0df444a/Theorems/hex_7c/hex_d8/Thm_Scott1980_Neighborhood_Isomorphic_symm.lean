-- Prove2me | Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
-- name    : Scott1980.Neighborhood.Isomorphic.symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:42.564193+00:00
-- url     : https://prove2.me/theorems/7cd86e56-23a8-5753-9b82-8a3d54791e2e
-- title:
--   Isomorphic: symm
-- statement:
--   `≅ᴰ` is symmetric (`OrderIso.symm`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L476-L478
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L476-L478

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Isomorphic.symm {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    (h : V₀ ≅ᴰ V₁) : V₁ ≅ᴰ V₀ := by sorry
