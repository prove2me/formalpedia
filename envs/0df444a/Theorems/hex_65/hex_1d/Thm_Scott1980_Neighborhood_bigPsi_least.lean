-- Prove2me | Theorems.hex_65.hex_1d.Thm_Scott1980_Neighborhood_bigPsi_least
-- name    : Scott1980.Neighborhood.bigPsi_least
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:52:37.319328+00:00
-- url     : https://prove2.me/theorems/651d2578-bfbe-542e-bb2f-4706a720c344
-- title:
--   Neighborhood: big Psi least
-- statement:
--   **Exercise 4.9 (Scott 1981, PRG-19).** `fix` is the *least* pre-fixed point of `Ψ`: any `θ` with
--   `Ψ(θ) ⊑ θ` satisfies `fix ⊑ θ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L78-L94
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L78-L94

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.bigPsi_least (V : NeighborhoodSystem α) (θ : (funSpace (funSpace V V) V).Element)
    (hθ : (bigPsi V).toElementMap θ ≤ θ) : toFilter (fixMap V) ≤ θ := by sorry
