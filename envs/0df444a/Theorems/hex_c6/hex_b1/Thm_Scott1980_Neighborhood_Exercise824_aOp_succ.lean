-- Prove2me | Theorems.hex_c6.hex_b1.Thm_Scott1980_Neighborhood_Exercise824_aOp_succ
-- name    : Scott1980.Neighborhood.Exercise824.aOp_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:02.792362+00:00
-- url     : https://prove2.me/theorems/c6b1b28e-1def-58b4-a527-ed400b05336f
-- title:
--   Exercise824: a Op succ
-- statement:
--   **The mutual recursion on approximants**: `aOp s t (n+1) = binOp s (aOp s t n) (bOp s t n)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L201-L205
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L201-L205

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.aOp_succ (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) (n : ℕ) :
    aOp s t (n + 1) = binOp s (aOp s t n) (bOp s t n) := by sorry
