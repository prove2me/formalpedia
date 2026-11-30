-- Prove2me | Theorems.hex_a0.hex_f0.Thm_Scott1980_Neighborhood_isFinitary_piU_of_formula
-- name    : Scott1980.Neighborhood.isFinitary_piU_of_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:50.258833+00:00
-- url     : https://prove2.me/theorems/a0f0d810-2a84-4b7a-9abc-642094db87ac
-- title:
--   Neighborhood: is Finitary pi U of formula
-- statement:
--   **Exercise 8.27(b)(1), assembled with (b)(0):** formula (ii) for `piD d` alone gives
--   `IsFinitary (piU d)`, i.e. (combined with the already-Pass 8.27(a)) the *entire* exercise for `d`
--   polymorphic. This pins down exactly what Exercise 8.27(b)(2)–(b)(3) need to supply: `hii`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L465-L469
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L465-L469

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitary_piU_of_formula {d : ApproximableMap U U}
    (hii : ∀ (x : (funSpace U U).Element) {Y}, ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X) :
    IsFinitary (piU d) := by sorry
