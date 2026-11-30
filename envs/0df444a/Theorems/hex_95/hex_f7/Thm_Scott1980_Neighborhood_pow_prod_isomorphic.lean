-- Prove2me | Theorems.hex_95.hex_f7.Thm_Scott1980_Neighborhood_pow_prod_isomorphic
-- name    : Scott1980.Neighborhood.pow_prod_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:45:44.429841+00:00
-- url     : https://prove2.me/theorems/95f775b6-ba97-5b11-b7cd-09e8c379d275
-- title:
--   Neighborhood: pow prod isomorphic
-- statement:
--   **Exercise 8.25 (Scott 1981, PRG-19), first step: `𝒟^∞ × 𝒟^∞ ≅ 𝒟^∞`**, for any `𝒟`. Specialized
--   to `𝒟 = 𝒰` this is Scott's `𝒰^∞ × 𝒰^∞ ≅ 𝒰^∞`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Pow.lean#L88-L90
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Pow.lean#L88-L90

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Mathlib.Logic.Equiv.Nat
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.pow_prod_isomorphic (V : NeighborhoodSystem α) :
    prod (iterSys V) (iterSys V) ≅ᴰ iterSys V := by sorry
