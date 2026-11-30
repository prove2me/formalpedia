-- Prove2me | Theorems.hex_8a.hex_12.Thm_Scott1980_Neighborhood_consUpd_foldl_flag_zero
-- name    : Scott1980.Neighborhood.consUpd_foldl_flag_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:18.720279+00:00
-- url     : https://prove2.me/theorems/8a12f6f1-c130-5673-a5f3-0ef53cec2583
-- title:
--   Neighborhood: cons Upd foldl flag zero
-- statement:
--   Once the flag is `0`, the fold keeps it `0` (inconsistency persists).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L403-L414
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L403-L414

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.consUpd_foldl_flag_zero (projFn fc : ℕ → ℕ) (el : List ℕ) (b a : ℕ) :
    (List.foldl (fun s x => consUpd P projFn fc s x)
      (Nat.pair b (Nat.pair a 0)) el).unpair.2.unpair.2 = 0 := by sorry
