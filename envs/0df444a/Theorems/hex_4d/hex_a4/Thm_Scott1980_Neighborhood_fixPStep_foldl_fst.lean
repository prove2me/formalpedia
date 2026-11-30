-- Prove2me | Theorems.hex_4d.hex_a4.Thm_Scott1980_Neighborhood_fixPStep_foldl_fst
-- name    : Scott1980.Neighborhood.fixPStep_foldl_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:50.858212+00:00
-- url     : https://prove2.me/theorems/4da47dbe-81be-592e-9637-48e151fe649f
-- title:
--   Neighborhood: fix PStep foldl fst
-- statement:
--   The `foldCode` tracks the last index reached.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L263-L279
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L263-L279

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixPStep_foldl_fst (fincl : ℕ → ℕ) (c : ℕ) :
    ∀ (full : List ℕ) (prev fl : ℕ),
      (List.foldl (fixPStep fincl c) (Nat.pair prev fl) full).unpair.1 = gLastOf prev full := by sorry
