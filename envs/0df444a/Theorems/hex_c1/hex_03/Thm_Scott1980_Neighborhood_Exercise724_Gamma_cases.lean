-- Prove2me | Theorems.hex_c1.hex_03.Thm_Scott1980_Neighborhood_Exercise724_Gamma_cases
-- name    : Scott1980.Neighborhood.Exercise724.Gamma_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:43.337128+00:00
-- url     : https://prove2.me/theorems/c103a0cc-76b2-4eed-b355-50f750ea52a8
-- title:
--   Exercise724: Gamma cases
-- statement:
--   **The defining equation of `Γ`, read as a theorem.** Every `γ ∈ Γ` is either `*` or `(i, γ')`
--   for some `i, γ'`: `Γ = (⋃ᵢ {i} × Γ) ∪ {*}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L105-L116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L105-L116

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.Gamma_cases (γ : Gamma) : γ = star ∨ ∃ i γ', γ = cons i γ' := by sorry
