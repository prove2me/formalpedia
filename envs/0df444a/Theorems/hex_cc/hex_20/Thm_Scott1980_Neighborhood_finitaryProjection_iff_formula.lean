-- Prove2me | Theorems.hex_cc.hex_20.Thm_Scott1980_Neighborhood_finitaryProjection_iff_formula
-- name    : Scott1980.Neighborhood.finitaryProjection_iff_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:31.575931+00:00
-- url     : https://prove2.me/theorems/cc205ff4-aa56-5a45-8432-ce6b10754006
-- title:
--   Neighborhood: finitary Projection iff formula
-- statement:
--   **Theorem 8.5 (Scott 1981, PRG-19), in full.** `a : E → E` is a finitary projection iff it
--   satisfies the step-closure formula `a(x) = {Y ∈ E ∣ ∃X∈x, X⊆Y ∧ XaX}` for every `x ∈ |E|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L432-L435
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L432-L435

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.finitaryProjection_iff_formula (a : ApproximableMap E E) :
    IsFinitaryProjection a ↔ ∀ (x : E.Element) {Y : Set α}, (a.toElementMap x).mem Y ↔
      E.mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ a.rel X X := by sorry
