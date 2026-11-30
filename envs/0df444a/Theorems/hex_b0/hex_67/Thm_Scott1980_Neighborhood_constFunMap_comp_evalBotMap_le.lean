-- Prove2me | Theorems.hex_b0.hex_67.Thm_Scott1980_Neighborhood_constFunMap_comp_evalBotMap_le
-- name    : Scott1980.Neighborhood.constFunMap_comp_evalBotMap_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:40:29.978897+00:00
-- url     : https://prove2.me/theorems/b067dd6f-54fd-4942-87cf-ff7767161704
-- title:
--   Neighborhood: const Fun Map comp eval Bot Map le
-- statement:
--   `const_{φ(⊥)} ≤ φ` pointwise, since `φ(⊥) ≤ φ(x)` for every `x` (monotonicity,
--   `toElementMap_mono`, Proposition 2.2(iii), applied to `⊥ ≤ x`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L176-L185
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L176-L185

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.constFunMap_comp_evalBotMap_le :
    (constFunMap A B).comp (evalBotMap A B) ≤ idMap (funSpace A B) := by sorry
