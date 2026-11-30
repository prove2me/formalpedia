-- Prove2me | Theorems.hex_99.hex_f7.Thm_Scott1980_Neighborhood_VX_splitVLeft
-- name    : Scott1980.Neighborhood.VX_splitVLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:24:14.058048+00:00
-- url     : https://prove2.me/theorems/99f7545f-fb64-4074-9ae0-b0de79597b0d
-- title:
--   Neighborhood: VX split VLeft
-- statement:
--   **`splitVLeft` realizes `Y := levelSet (k+1) (2^ℓ₀)`**, `V_no_minimal`'s "left" half.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L412-L421
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L412-L421

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.VX_splitVLeft (n : ℕ) :
    VX (splitVLeft n) = levelSet (splitVMinLevel n + 1) (2 ^ splitVBit n) := by sorry
