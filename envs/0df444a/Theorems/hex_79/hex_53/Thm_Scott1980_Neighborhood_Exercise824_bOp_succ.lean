-- Prove2me | Theorems.hex_79.hex_53.Thm_Scott1980_Neighborhood_Exercise824_bOp_succ
-- name    : Scott1980.Neighborhood.Exercise824.bOp_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:09:57.316612+00:00
-- url     : https://prove2.me/theorems/7953c715-4998-4a1b-9ed1-9afb7fa2f868
-- title:
--   Exercise824: b Op succ
-- statement:
--   **The mutual recursion on approximants**: `bOp s t (n+1) = binOp t (aOp s t n) (bOp s t n)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L208-L212
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L208-L212

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.bOp_succ (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) (n : ℕ) :
    bOp s t (n + 1) = binOp t (aOp s t n) (bOp s t n) := by sorry
