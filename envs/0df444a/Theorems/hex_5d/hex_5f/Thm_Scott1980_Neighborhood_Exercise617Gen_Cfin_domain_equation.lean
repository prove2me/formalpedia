-- Prove2me | Theorems.hex_5d.hex_5f.Thm_Scott1980_Neighborhood_Exercise617Gen_Cfin_domain_equation
-- name    : Scott1980.Neighborhood.Exercise617Gen.Cfin_domain_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:12:42.597142+00:00
-- url     : https://prove2.me/theorems/5d5fef13-19d0-52bc-880c-468643b0ef8d
-- title:
--   Exercise617 Gen: Cfin domain equation
-- statement:
--   **`Cₙ ≅ 𝟙 + (n+1)·Cₙ`** over the alphabet `Fin (n+1)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise617Gen.lean#L1481-L1482
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise617Gen.lean#L1481-L1482

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]

theorem Scott1980.Neighborhood.Exercise617Gen.Cfin_domain_equation (n : ℕ) : Cn (Fin (n + 1)) ≅ᴰ CCn (Fin (n + 1)) := by sorry
