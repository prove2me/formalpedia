-- Prove2me | Theorems.hex_a1.hex_53.Thm_Scott1980_Neighborhood_Exercise722_catEps_accepts
-- name    : Scott1980.Neighborhood.Exercise722.catEps_accepts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:35.064546+00:00
-- url     : https://prove2.me/theorems/a1537d75-8e18-504b-850a-8170da0b9428
-- title:
--   Exercise722: cat Eps accepts
-- statement:
--   **The concatenation automaton recognises exactly the concatenation language.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L177-L192
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L177-L192

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)

theorem Scott1980.Neighborhood.Exercise722.catEps_accepts :
    (catEps M₁ M₂).accepts = concat M₁.accepts M₂.accepts := by sorry
