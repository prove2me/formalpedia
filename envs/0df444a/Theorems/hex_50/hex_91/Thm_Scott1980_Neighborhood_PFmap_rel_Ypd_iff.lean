-- Prove2me | Theorems.hex_50.hex_91.Thm_Scott1980_Neighborhood_PFmap_rel_Ypd_iff
-- name    : Scott1980.Neighborhood.PFmap_rel_Ypd_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:59.969777+00:00
-- url     : https://prove2.me/theorems/509145b8-86e8-56dc-a89a-2a0fd0aeda7c
-- title:
--   Neighborhood: PFmap rel Ypd iff
-- statement:
--   **Exercise 7.19 — the relation of `ℙf` at the level of `ℙ𝒟`-codes.** Over the canonical
--   presentations of Proposition 7.10, `(ℙf).rel (Y_c) (Y_d) ↔ ∀ a ∈ dl c, ∃ b ∈ dl d, Xₐ f Y_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L289-L305
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L289-L305

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmap_rel_Ypd_iff (P : ComputablePresentation V) (Q : ComputablePresentation W)
    (f : ApproximableMap V W) {c d : ℕ} :
    (PFmap f).rel (V.Ypd P c) (W.Ypd Q d) ↔
      ∀ a ∈ decodeList c, ∃ b ∈ decodeList d, f.rel (P.X a) (Q.X b) := by sorry
