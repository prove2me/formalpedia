-- Prove2me | Theorems.hex_49.hex_93.Thm_Scott1980_Neighborhood_finite_element_of_isFinite
-- name    : Scott1980.Neighborhood.finite_element_of_isFinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:45.089585+00:00
-- url     : https://prove2.me/theorems/4993d61a-eff4-5945-aafa-2864ce8f03c7
-- title:
--   Neighborhood: finite element of is Finite
-- statement:
--   **A finite system has a finite element domain.** A filter `x : |D|` is determined by which of
--   the (finitely many) neighbourhoods it contains, so `x ↦ {p | x.mem p.1}` injects `|D|` into the
--   finite powerset `Set {X // D.mem X}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L125-L136
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L125-L136

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.finite_element_of_isFinite {α : Type*} {D : NeighborhoodSystem α} (h : D.IsFinite) :
    Finite D.Element := by sorry
