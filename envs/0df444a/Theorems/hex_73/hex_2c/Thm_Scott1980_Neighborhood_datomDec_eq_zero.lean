-- Prove2me | Theorems.hex_73.hex_2c.Thm_Scott1980_Neighborhood_datomDec_eq_zero
-- name    : Scott1980.Neighborhood.datomDec_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:05.359962+00:00
-- url     : https://prove2.me/theorems/732cb182-f736-4ab3-b2ae-e076127191af
-- title:
--   Neighborhood: datom Dec eq zero
-- statement:
--   The complementary fact to `datomDec_spec`: whenever the `D`-side atom is *non*-empty,
--   `datomDec` reads out exactly `0` (not just "`≠ 1`") — needed so `selectFn`'s zero-branch actually
--   fires in the per-step unfoldings below.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L292-L296
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L292-L296

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.datomDec_eq_zero (posC negC : ℕ) (h : DAtom (P0 P) (decodeList posC) (decodeList negC) ≠ ∅) :
    datomDec P (Nat.pair posC negC) = 0 := by sorry
