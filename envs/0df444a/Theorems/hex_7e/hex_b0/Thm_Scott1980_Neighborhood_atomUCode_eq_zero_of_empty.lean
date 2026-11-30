-- Prove2me | Theorems.hex_7e.hex_b0.Thm_Scott1980_Neighborhood_atomUCode_eq_zero_of_empty
-- name    : Scott1980.Neighborhood.atomUCode_eq_zero_of_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:12:52.819164+00:00
-- url     : https://prove2.me/theorems/7eb001ae-7a20-5cb3-a9aa-965902f957b5
-- title:
--   Neighborhood: atom UCode eq zero of empty
-- statement:
--   **Junk is frozen at `0`.** Once a bit-source's `D`-side atom is empty, its `U`-code stays `0`
--   forever after (both hypothetical continuations of an already-empty atom are themselves empty, so
--   `atomUCode_succ`'s outer `selectFn` always lands on its `0` branch).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L564-L578
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L564-L578

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_eq_zero_of_empty {n k : ℕ} (h : atomUEmpty P n k = 1) :
    atomUCode P (n + 1) k = 0 := by sorry
