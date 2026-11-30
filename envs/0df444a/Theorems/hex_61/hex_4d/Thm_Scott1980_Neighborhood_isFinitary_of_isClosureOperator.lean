-- Prove2me | Theorems.hex_61.hex_4d.Thm_Scott1980_Neighborhood_isFinitary_of_isClosureOperator
-- name    : Scott1980.Neighborhood.isFinitary_of_isClosureOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:58.022761+00:00
-- url     : https://prove2.me/theorems/614db74b-f03f-41bf-8827-68b428affb12
-- title:
--   Neighborhood: is Finitary of is Closure Operator
-- statement:
--   **Exercise 8.14 (Scott 1981, PRG-19), the main theorem.** For any closure operator
--   `a : E → E`, the fixed-point set of `a` is a finitary domain.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise814.lean#L382-L383
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise814.lean#L382-L383

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_72.hex_ee.Def_Scott1980_Neighborhood_Exercise814
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E} (h : IsClosureOperator a)

theorem Scott1980.Neighborhood.isFinitary_of_isClosureOperator (h : IsClosureOperator a) : IsFinitary a := by sorry
