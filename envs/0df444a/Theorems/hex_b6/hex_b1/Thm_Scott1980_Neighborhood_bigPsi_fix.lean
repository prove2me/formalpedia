-- Prove2me | Theorems.hex_b6.hex_b1.Thm_Scott1980_Neighborhood_bigPsi_fix
-- name    : Scott1980.Neighborhood.bigPsi_fix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:52:19.434595+00:00
-- url     : https://prove2.me/theorems/b6b18cd8-3aab-5b60-b0af-c5301d9e2412
-- title:
--   Neighborhood: big Psi fix
-- statement:
--   **Exercise 4.9 (Scott 1981, PRG-19).** `fix` is a *fixed point* of `Ψ`: `Ψ(fix) = fix`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L68-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L68-L74

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.bigPsi_fix (V : NeighborhoodSystem α) :
    (bigPsi V).toElementMap (toFilter (fixMap V)) = toFilter (fixMap V) := by sorry
