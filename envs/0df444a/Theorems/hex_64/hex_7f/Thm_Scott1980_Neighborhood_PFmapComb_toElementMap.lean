-- Prove2me | Theorems.hex_64.hex_7f.Thm_Scott1980_Neighborhood_PFmapComb_toElementMap
-- name    : Scott1980.Neighborhood.PFmapComb_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:30.182145+00:00
-- url     : https://prove2.me/theorems/647f2d2d-4e79-4b72-b950-1a700046b9ab
-- title:
--   Neighborhood: PFmap Comb to Element Map
-- statement:
--   **Exercise 7.19 — faithfulness of `PFmapComb`.** Under the function-space correspondence of
--   Theorem 3.10 (`toFilter f` is the point of `(D → E)` fixed by `f`), `PFmapComb` really does send
--   `f` to `ℙf`, at **every** `f` — not merely the finite/principal points. The forward direction is
--   immediate; the backward direction is where the work is: given `ℙf ∈ Ψ`, `exists_stepFun_forall_PFmap_rel`
--   manufactures a finite neighbourhood `stepFun M ∋ f` all of whose members `g` already satisfy `ℙg ∈ Ψ`,
--   i.e. `Ψ` is reached from a genuine (finite) neighbourhood of `f`, exactly as continuity demands.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L451-L467
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L451-L467

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmapComb_toElementMap (f : ApproximableMap V W) :
    (PFmapComb V W).toElementMap (toFilter f) = toFilter (PFmap f) := by sorry
